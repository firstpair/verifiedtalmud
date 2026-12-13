import VerifiedTalmud.Catalog

namespace Talmud.BoneMaterial
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 8:6:1–2.
MODELING: The Hebrew says enough bone to make a spoon. Leave the meaning of Judah’s alternative open between a tooth and a key, with hypothetical ordered requirements. Do not infer their order relative to the spoon. -/

def test (p : Option Person) (spoon keyAmount n : Nat) :=
  (if p=some «rabbi-yehudah-b-ilai» then keyAmount else spoon)≤n

theorem ambiguity (s a b n : Nat) (h : a≤b) : (¬(test (some «rabbi-yehudah-b-ilai») s a n ↔ test (some «rabbi-yehudah-b-ilai») s b n)) ↔ a≤n ∧ n<b := by
  simp [test] <;> omega

theorem robust (s a b : Nat) : (∃ n, test none s a n ∧ ¬test (some «rabbi-yehudah-b-ilai») s a n ∧ ¬test (some «rabbi-yehudah-b-ilai») s b n) ↔ s<min a b := by
  simp [test]
  constructor
  · rintro ⟨n,h⟩; omega
  · intro h; exact ⟨s,by omega⟩

end Talmud.BoneMaterial
