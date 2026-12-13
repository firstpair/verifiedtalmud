import VerifiedTalmud.Catalog

namespace Talmud.BeamGap
open Catalog

/- SOURCE: Eruvin 14a:9–11.
MODELING: Only the height constraints in Abaye’s comparison. Assume the combined supports meet the separate brick condition. Let c be the number of handbreadths in the chosen cubit. -/

def acceptable (teacher : Person) (lo hi c : Nat) :=
  10 ≤ lo ∧ lo ≤ hi ∧
  (teacher = «rabbi-yehudah-b-ilai» ∨ (teacher = «rabbi-yose-b-yehudah» ∧ hi ≤ 20*c))

theorem divide (lo hi c : Nat) :
    acceptable «rabbi-yehudah-b-ilai» lo hi c ∧
    ¬ acceptable «rabbi-yose-b-yehudah» lo hi c ↔ 10 ≤ lo ∧ lo ≤ hi ∧ 20*c < hi := by
  have ne : «rabbi-yose-b-yehudah» ≠ «rabbi-yehudah-b-ilai» := by decide
  simp [acceptable,ne]
  omega

theorem room (d c : Nat) :
    (∃ lo, acceptable «rabbi-yose-b-yehudah» lo (lo+d) c) ↔ 10+d ≤ 20*c := by
  have ne : «rabbi-yose-b-yehudah» ≠ «rabbi-yehudah-b-ilai» := by decide
  simp only [acceptable,ne,false_or,true_and]
  constructor
  · rintro ⟨lo,k⟩
    omega
  · exact fun h => ⟨10,by omega⟩

theorem ceiling (c : Nat) (pos : 0 < c) :
    acceptable «rabbi-yose-b-yehudah» 10 (20*c) c ∧
    ¬ acceptable «rabbi-yose-b-yehudah» 10 (20*c+1) c := by
  have ne : «rabbi-yose-b-yehudah» ≠ «rabbi-yehudah-b-ilai» := by decide
  simp only [acceptable,ne,false_or,true_and]
  omega

end Talmud.BeamGap
