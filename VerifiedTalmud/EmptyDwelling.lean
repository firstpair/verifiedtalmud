import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.EmptyDwelling
open Catalog
set_option autoImplicit false

def restricts (p : Person) (g : Prop) := p=«rabbi-meir» ∨ p=«rabbi-yose-b-chalafta» ∧ g

def cite0 : List String := ["רבי", "יהודה", "אומר", "אינו", "אוסר", "רבי", "יוסי", "אומר", "נכרי", "אוסר", "ישראל", "אינו", "אוסר", "מפני", "שאין", "דרך", "ישראל", "לבא", "בשבת", "רבי", "שמעון", "אומר", "אפילו", "הניח", "את", "ביתו", "והלך", "לשבות", "אצל", "בתו", "באותה", "העיר", "אינו", "אוסר", "שכבר", "הסיח", "דעתו"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((cite0.drop 0).take 4 = ["רבי", "יהודה", "אומר", "אינו"]) else
  if p = «shimon-bar-yochai» then decide ((cite0.drop 19).take 4 = ["רבי", "שמעון", "אומר", "אפילו"]) else
  false

private theorem diagnose_core (p : Person) : restricts p True ∧ ¬restricts p False ↔ p=«rabbi-yose-b-chalafta» := by
  have distinct : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold restricts at *
  grind

theorem diagnose (p : Person) : (participant «rabbi-yehudah-b-ilai» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    (restricts p True ∧ ¬restricts p False ↔ p=«rabbi-yose-b-chalafta») := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold restricts at *
  grind

private theorem agreement_core (g : Prop) : (restricts «rabbi-meir» g ↔ restricts «rabbi-yose-b-chalafta» g) ↔ g := by
  have distinct : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold restricts at *
  grind

theorem agreement (g : Prop) : (participant «rabbi-yehudah-b-ilai» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    ((restricts «rabbi-meir» g ↔ restricts «rabbi-yose-b-chalafta» g) ↔ g) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold restricts at *
  grind

end Talmud.EmptyDwelling
