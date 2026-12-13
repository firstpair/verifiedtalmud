import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 10b:1-2. Mar Ukva’s example lacks donor ignorance and Rabbi Abba’s lacks recipient ignorance. The fund proposal adds a trusted administrator.
MODEL: Compare the two anonymity requirements separately with trust held independent.
-/
namespace Talmud.AnonymousDonationChannels
open Catalog

def test (v : Person) (donorKnows recipientKnows trusted : Prop) := trusted ∧ (v=«mar-ukva» ∧ ¬donorKnows ∨ v=«rabbi-abba» ∧ ¬recipientKnows)

theorem criterion (d r t : Prop) :
    test «mar-ukva» d r t ∧ test «rabbi-abba» d r t ↔ t ∧ ¬(d ∨ r) := by
  simp [test,«mar-ukva»,«rabbi-abba»] at * <;> grind

theorem boundary (d r t : Prop) :
    (test «mar-ukva» d r t ↔ test «rabbi-abba» d r t) ↔ (t → (d ↔ r)) := by
  simp [test,«mar-ukva»,«rabbi-abba»] at * <;> grind

end Talmud.AnonymousDonationChannels
