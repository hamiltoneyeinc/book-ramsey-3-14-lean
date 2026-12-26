module
public import LeapsInBounds.Proofs.B314.Charts
public import LeapsInBounds.Proofs.B314.Prices

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Sample

/-- Repeated coefficients take a single bit. Other values use a
signed field of 49 to 70 bits, converted to the 72-bit slot bias. -/
def coefficients (n common:Nat) : Reader Nat := do
  let mut z := 0
  for i in [:n] do
    let x ← if (← field 1) == 0 then pure (2^71+common) else do
      let w:=49+3*(← field 3)
      pure (2^71-2^(w-1)+(← field w))
    z := z + (x <<< (72*i))
  return z

def weightValue : Reader Nat := do field (← field 6)

/-- Range asymmetric numeral coding. Of 20q slots, 16q hold the
ordinary signed values. The remaining intervals represent 0, m and
−m with frequencies 2q, q and q, recycling their offsets. -/
def component (m:Nat) : Reader Nat := do
  let q:=m/8
  let z ← getThe Nat
  let r:=z%(20*q)
  let t:=z/(20*q)
  let (x,s,k):=if r<2*m then (32768-m+r,1,r)
    else if r<18*q then (32768,2*q,16*q)
    else if r<19*q then (32768+m,q,18*q)
    else (32768-m,q,19*q)
  set (t*s+(r-k))
  return x

def vectorCode (d n:Nat) : Reader Nat := do
  let mut v := 0
  for i in [:n] do
    v := v + ((← component (2^d)) <<< (16*i))
  return v

def vectors (d n:Nat) : Reader (List (Nat × Nat)) := do
  fields (← field 6) do return (← weightValue, ← vectorCode d n)
