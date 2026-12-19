import VerifiedTalmud.Catalog
/-! 121a:11. Use Rabbi Elazar’s limitation on the talons and Rav Pappa’s clarification for the beak. Only the embedded part and the inner membrane count among these four portions. The objection rules out counting the hard exterior. It does not rule out the inner part specified at 121a:12. -/
namespace Talmud.BeakAndTalonBoundaries
open Catalog

def words : List String := ["תנן", "התם", "החרטום", "והצפרנים", "מיטמאין", "ומטמאין", "ומצטרפין", "חרטום", "עץ", "בעלמא", "הוא"]

def context121ap12 : List String := ["אמר", "רבי", "אלעזר", "בחרטום", "תחתון", "תחתון", "נמי", "עץ", "בעלמא", "הוא", "אמר", "רב", "פפא", "תחתון", "של", "עליון"]
def context121ap13 : List String := ["צפרנים", "אמר", "רבי", "אלעזר", "מקום", "המובלעים", "בבשר"]
inductive Part where
  | hardBeak | membrane | exposedClaw | embeddedClaw
  deriving DecidableEq
def joins : Part → Bool
  | .membrane | .embeddedClaw => true
  | _ => false
def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((context121ap12.drop 0).take 3 = ["אמר", "רבי", "אלעזר"]) else
  if p = «rav-pappa» then decide ((context121ap12.drop 10).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (x : Part) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 2).take 5 = ["החרטום", "והצפרנים", "מיטמאין", "ומטמאין", "ומצטרפין"]) ∧
    (((context121ap12.drop 13).take 3 = ["תחתון", "של", "עליון"] ∧ (context121ap13.drop 4).take 3 = ["מקום", "המובלעים", "בבשר"]) ∧ (joins x = true ↔ x = .membrane ∨ x = .embeddedClaw)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 7).take 4 = ["חרטום", "עץ", "בעלמא", "הוא"]) ∧
    (((context121ap12.drop 13).take 3 = ["תחתון", "של", "עליון"] ∧ (context121ap13.drop 4).take 3 = ["מקום", "המובלעים", "בבשר"]) ∧ (joins .hardBeak = false ∧ joins .membrane = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BeakAndTalonBoundaries
