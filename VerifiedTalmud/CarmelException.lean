import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Taanit 2:8:2. Simlai appeals to a direct command to resolve the question about Elijah's offering during the ban.
MODEL: A single act and an exceptional warrant. No claim that this supplies a general legal permission.
-/
namespace Talmud.CarmelException
open Catalog

def reconciles (v actor : Person) (ban command : Prop) :=
  ban → v=«rabbi-simlai» ∧ actor=«elijah» ∧ command

theorem need (b c : Prop) :
    ¬reconciles «rabbi-simlai» «elijah» b c ↔ b ∧ ¬c := by
  simp [reconciles]

theorem noTransfer (b c : Prop) (h : b) (ok : reconciles «rabbi-simlai» «elijah» b c)
    (p : Person) :
    reconciles «rabbi-simlai» p b c ↔ p=«elijah» := by
  simp [reconciles,h] at *; grind

end Talmud.CarmelException
