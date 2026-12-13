import VerifiedTalmud.Catalog

namespace Talmud.MajorityEntry
open Catalog

/- SOURCE: Zevachim 33a:6.
MODELING: Joseph's alternate explanation entails head and majority entry. Represent the latter as strictly more counted units inside than outside. -/

def majorityEntry (p : Person) (head : Prop) (inside : Nat) (outside : Nat) := p=«rav-yosef-b-chiyya» ∧ (head ∧ outside<inside)

theorem criterion (head : Prop) (inside : Nat) (outside : Nat) : majorityEntry «rav-yosef-b-chiyya» head inside outside ↔ head ∧ inside+outside<2*inside := by
  unfold majorityEntry at *
  grind

theorem consequence (head : Prop) (inside : Nat) (outside : Nat) (h : majorityEntry «rav-yosef-b-chiyya» head inside outside) : ¬majorityEntry «rav-yosef-b-chiyya» head (inside-1) (outside+1) ↔ inside≤outside+2 := by
  unfold majorityEntry at *
  grind

end Talmud.MajorityEntry
