import VerifiedTalmud.Catalog
/-! Makkot 6b:1–5. Keep the rule for joining two pairs of
witnesses distinct from Rabbi Yose’s requirement about the warning. For
the latter use exactly two witnesses and count only those who warn. -/
namespace Talmud.WindowEvidence
open Catalog

def warnings (p : Person) (a b : Nat) := p = «rabbi-yose-b-chalafta» ∧ a ≤ 1 ∧ b ≤ 1 ∧ 2 ≤ a+b
theorem both (a b : Nat) : warnings «rabbi-yose-b-chalafta» a b ↔ a = 1 ∧ b = 1 := by
  simp [warnings]
  omega
theorem outsider (a b other : Nat) (h : a+b+other = 2) :
    warnings «rabbi-yose-b-chalafta» a b ↔ other = 0 ∧ a ≤ 1 ∧ b ≤ 1 := by
  rw [both]
  omega
def isolated (reporter : Person) (seen : Nat) (linked : Prop) :=
  reporter = «rav» ∧ seen = 2 ∧ ¬linked
theorem countAlone :
    ¬∃ f : Nat → Prop, ∀ linked, isolated «rav» 2 linked ↔ f 2 := by
  rintro ⟨f,h⟩
  have t := (h False).mp ⟨rfl,rfl,id⟩
  exact ((h True).mpr t).2.2 trivial

end Talmud.WindowEvidence
