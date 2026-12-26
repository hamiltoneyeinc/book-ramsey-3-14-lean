module
public import LeapsInBounds.Proofs.B314.EightCertificates
public import LeapsInBounds.Proofs.B314.EightSound

public section
namespace LeapsInBounds.Proofs.B314
open Triangle Star.Eight

theorem eightCases : EightCases := by
  intro A h p f x l s a u z v r
  obtain ⟨_,_,_,_,_,_,_,_,_,_,m⟩ := r.1
  exact eliminate h r (complete m)

theorem noSpoke {A : M} (h : Avoid A) {p q y : V} (sp : Triangle.Spoke A p q y) : False :=
  noSpoke_of_eight eightCases h sp

theorem noTall {A : M} (h : Avoid A) : ¬Tall A := by
  intro t
  obtain ⟨_,_,_,s⟩ := Triangle.start h t
  exact noSpoke h s

theorem faceRequired_unconditional {A : M} (h : Avoid A) : ∃ u v w, Face A u v w :=
  faceRequired h (noTall h)

theorem upper32_of_maximal_face
    (face : ∀ {A : M}, Avoid A → ¬Tall A → ∀ {r}, Triangle.Maximal A r → False) :
    LeapsInBounds.BookRamsey.UpperBound 3 14 32 :=
  Triangle.upper32_of_triangles noSpoke face
