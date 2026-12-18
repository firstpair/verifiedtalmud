import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.NazirRestart
open Catalog

/- SOURCE: Keritot 9b:3–5.
MODELING: Assume matched repeated cycles. The question is whether a new period began before the first opportunity for an offering on day eight. -/

def fresh (p : Person) (day : Nat) :=
 (p=«rabbi-yose-b-yehudah» ∧ (7≤day)) ∨ (p=rabi ∧ (8≤day))

def attribution3 : List String := ["אמר", "רב", "חסדא", "רבי", "יוסי", "בר'", "יהודה", "היא", "דאמר", "נזירות", "דטהרה", "משביעי", "הוא", "דחיילא", "עליה", "ומשכחת", "לה", "כגון", "שנטמא", "בשביעי", "וחזר", "ונטמא", "בשביעי", "וכיון", "דלא", "יצא", "שעה", "הראויה", "להקריב", "בה", "קרבן", "אינו", "חייב", "אלא", "קרבן", "אחד"]

def participant (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((attribution3.drop 0).take 4 = ["אמר", "רב", "חסדא", "רבי"]) else
  false

theorem contrast (day : Nat) : (participant «rav-chisda» = true) ∧
    (fresh «rabbi-yose-b-yehudah» day ∧ ¬fresh rabi day ↔ day=7) := by
  refine ⟨by decide, ?_⟩
  have ne : «rabbi-yose-b-yehudah» ≠ rabi := by decide
  unfold fresh; grind

theorem intersection (day : Nat) : (participant «rav-chisda» = true) ∧
    (fresh «rabbi-yose-b-yehudah» day ∧ fresh rabi day ↔ 8≤day) := by
  refine ⟨by decide, ?_⟩
  have ne : «rabbi-yose-b-yehudah» ≠ rabi := by decide
  unfold fresh; grind

end Talmud.NazirRestart
