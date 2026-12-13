import VerifiedTalmud.Catalog

namespace Talmud.NamesakeReceipt
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 10:7:1–2.
MODELING: The two men called Yose ben Simeon are illustrative namesakes. Treat distinguishing grandfather, mark or priesthood as independent ways to resolve the otherwise identical records. -/

def distinguish (ancestor mark priest : Prop) := ancestor ∨ mark ∨ priest

theorem gap (a b : Prop) : distinguish a b True ∧ ¬distinguish a b False ↔ ¬a ∧ ¬b := by
  unfold distinguish at *
  grind

theorem robust (a b c : Prop) : distinguish False b c ∧ distinguish a False c ∧ distinguish a b False ↔ (a ∧ b) ∨ (a ∧ c) ∨ (b ∧ c) := by
  unfold distinguish at *
  grind

end Talmud.NamesakeReceipt
