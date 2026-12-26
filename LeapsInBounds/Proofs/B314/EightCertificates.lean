module
public import LeapsInBounds.Proofs.B314.EightBatch0_0
public import LeapsInBounds.Proofs.B314.EightBatch0_1
public import LeapsInBounds.Proofs.B314.EightBatch0_2
public import LeapsInBounds.Proofs.B314.EightBatch0_3
public import LeapsInBounds.Proofs.B314.EightBatch0_4
public import LeapsInBounds.Proofs.B314.EightBatch0_5
public import LeapsInBounds.Proofs.B314.EightBatch0_6
public import LeapsInBounds.Proofs.B314.EightBatch0_7
public import LeapsInBounds.Proofs.B314.EightBatch0_8
public import LeapsInBounds.Proofs.B314.EightBatch0_9
public import LeapsInBounds.Proofs.B314.EightBatch0_10
public import LeapsInBounds.Proofs.B314.EightBatch1_0
public import LeapsInBounds.Proofs.B314.EightBatch1_1
public import LeapsInBounds.Proofs.B314.EightBatch1_2
public import LeapsInBounds.Proofs.B314.EightBatch1_3
public import LeapsInBounds.Proofs.B314.EightBatch1_4
public import LeapsInBounds.Proofs.B314.EightBatch1_5
public import LeapsInBounds.Proofs.B314.EightBatch1_6
public import LeapsInBounds.Proofs.B314.EightBatch1_7
public import LeapsInBounds.Proofs.B314.EightBatch1_8
public import LeapsInBounds.Proofs.B314.EightBatch1_9
public import LeapsInBounds.Proofs.B314.EightBatch2_0
public import LeapsInBounds.Proofs.B314.EightBatch2_1
public import LeapsInBounds.Proofs.B314.EightBatch3_0
public import LeapsInBounds.Proofs.B314.EightBatch3_1
public import LeapsInBounds.Proofs.B314.EightBatch3_2
public import LeapsInBounds.Proofs.B314.EightBatch3_3

@[expose] public section
namespace LeapsInBounds.Proofs.B314.Triangle.Star.Eight
open Base Finset Short Profile Nine
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

theorem done0 : Complete 1 4160 := by
  obtain ⟨a,b,x,y⟩ := first0
  refine ⟨groups0,ys0,a,b,x,y,?_⟩
  simp [groups0]
  exact ⟨closed0_0,closed0_1,closed0_2,closed0_3,closed0_4,closed0_5,closed0_6,closed0_7,closed0_8,closed0_9,closed0_10⟩

theorem done1 : Complete 65 4096 := by
  obtain ⟨a,b,x,y⟩ := first1
  refine ⟨groups1,ys1,a,b,x,y,?_⟩
  simp [groups1]
  exact ⟨closed1_0,closed1_1,closed1_2,closed1_3,closed1_4,closed1_5,closed1_6,closed1_7,closed1_8,closed1_9⟩

theorem done2 : Complete 65 4097 := by
  obtain ⟨a,b,x,y⟩ := first2
  refine ⟨groups2,ys2,a,b,x,y,?_⟩
  simp [groups2]
  exact ⟨closed2_0,closed2_1⟩

theorem done3 : Complete 65 266240 := by
  obtain ⟨a,b,x,y⟩ := first3
  refine ⟨groups3,ys3,a,b,x,y,?_⟩
  simp [groups3]
  exact ⟨closed3_0,closed3_1,closed3_2,closed3_3⟩

theorem complete {c d : ℕ} (m : (c,d) ∈ caps) : Complete c d := by
  simp only [caps,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
  rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact done0
  · exact done1
  · exact done2
  exact done3
