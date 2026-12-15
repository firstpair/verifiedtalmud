import VerifiedTalmud.Catalog
/-! 67a:5–6. Some true records agreement that houses are included. Some false marks disagreement over inclusion and none marks silence in this account. Keep the alternate wording distinct from the first account. Only darta occupies both roles. -/
namespace Talmud.TwoReportsOnTheSaleOfDarta
open Catalog

def paragraph5 : List String := ["ר\"א", "אומר", "המוכר", "את", "החצר", "לא", "מכר", "אלא", "אוירה", "של", "חצר:", "אמר", "(רבה)", "אי", "דאמר", "ליה", "דירתא", "דכולי", "עלמא", "לא", "פליגי", "דבתי", "משמע", "כי", "פליגי", "דא\"ל", "דרתא", "מר", "סבר", "תרביצא", "משמע", "ומר", "סבר", "בתי", "משמע"]
def paragraph6 : List String := ["איכא", "דאמרי", "אמר", "(רבה)", "אי", "דאמר", "ליה", "דרתא", "דכולי", "עלמא", "לא", "פליגי", "דבתי", "משמע", "כי", "פליגי", "דא\"ל", "חצר", "מר", "סבר", "חצר", "אוירא", "משמע", "ומר", "סבר", "כחצר", "המשכן"]

def words : List String := paragraph5 ++ paragraph6
inductive Term where | dirta | darta | courtyard deriving DecidableEq
abbrev verdict (later : Bool) (term : Term) : Option Bool := match term with
 | .dirta => if later then none else some true
 | .darta => some later
 | .courtyard => if later then some false else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 0).take 1 = ["ר\"א"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 12).take 1 = ["(רבה)"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 11 = ["ר\"א", "אומר", "המוכר", "את", "החצר", "לא", "מכר", "אלא", "אוירה", "של", "חצר:"] ∧
     (words.drop 13).take 10 = ["אי", "דאמר", "ליה", "דירתא", "דכולי", "עלמא", "לא", "פליגי", "דבתי", "משמע"] ∧
     (words.drop 23).take 4 = ["כי", "פליגי", "דא\"ל", "דרתא"]) ∧
    (verdict false .dirta = some true ∧ verdict false .darta = some false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Term) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 35).take 4 = ["איכא", "דאמרי", "אמר", "(רבה)"] ∧
     (words.drop 39).take 10 = ["אי", "דאמר", "ליה", "דרתא", "דכולי", "עלמא", "לא", "פליגי", "דבתי", "משמע"] ∧
     (words.drop 49).take 4 = ["כי", "פליגי", "דא\"ל", "חצר"]) ∧
    ((verdict false t = some false ∧ verdict true t = some true) ↔ t = Term.darta) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TwoReportsOnTheSaleOfDarta
