import VerifiedTalmud.Catalog
/-! 30a:3–4. The opening for a giant like Og is measured by his own body, not by the usual four handbreadths. There one can only demolish the wall and take him out, so the measure follows the case; for an ordinary corpse the standard measure holds. -/
namespace Talmud.OgNeedsADoorwayHisSize
open Catalog

def paragraph3 : List String := ["ומי", "אמר", "ר\"ש", "בן", "אלעזר", "הכי", "והתניא", "רבי", "שמעון", "בן", "אלעזר", "אומר", "עוג", "מלך", "הבשן", "פיתחו", "כמלואו"]
def paragraph4 : List String := ["ואביי", "התם", "היכי", "ליעביד", "הדומי", "נהדמיה", "[ונפקיה]"]

def words : List String := paragraph3 ++ paragraph4
abbrev opening (giant : Bool) (body : Nat) : Nat := if giant then body else 4

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 7).take 5 = ["רבי", "שמעון", "בן", "אלעזר", "אומר"]) else
  if p = «og» then decide ((words.drop 12).take 3 = ["עוג", "מלך", "הבשן"]) else
  if p = «abaye» then decide ((words.drop 17).take 1 = ["ואביי"]) else
  false

theorem textualCase (b : Nat) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «og» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 12).take 5 = ["עוג", "מלך", "הבשן", "פיתחו", "כמלואו"]) ∧
    (opening true b = b) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence  :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «og» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 21).take 2 = ["הדומי", "נהדמיה"]) ∧
    (opening false 10 = 4 ∧ opening true 10 = 10) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OgNeedsADoorwayHisSize
