import VerifiedTalmud.Catalog

namespace Talmud.TiedYears
open Catalog

/- SOURCE: Bava Batra 164b:1–4.
MODELING: Following the English identification of Rabbi’s objection, apply the tied instrument’s one-year offset within a reign. A receipt is dated no earlier than the loan. Test the apparent priority issue only. -/

def exposed (speaker : Person) (tied receipt : Prop) (year paid : Nat) :=
  speaker=rabi ∧ tied ∧ receipt ∧ paid<year+1

theorem window (t r : Prop) (a b : Nat) (h : a≤b) : exposed rabi t r a b ↔ t ∧ r ∧ b=a := by
  unfold exposed; grind

theorem prevent (a : Nat) (r : Prop) : (∀ b, a≤b → ¬exposed rabi True r a b) ↔ ¬r := by
  constructor
  · intro h; specialize h a (by omega); unfold exposed at h; grind
  · unfold exposed; grind

end Talmud.TiedYears
