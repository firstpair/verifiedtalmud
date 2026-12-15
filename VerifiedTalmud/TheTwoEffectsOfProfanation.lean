import VerifiedTalmud.Catalog
/-! 5b:19–21. Allow a specific textual exception for the widow and High Priest. Both a general rule of effectiveness and a special exception could explain the result. The first coordinate is profanation of the offspring and the second the mother’s disqualification from marriage to a priest. Compare the proposed shorter reading. -/
namespace Talmud.TheTwoEffectsOfProfanation
open Catalog

def paragraph19 : List String := ["והרי", "אלמנה", "לכהן", "גדול", "דרחמנא", "אמר", "(ויקרא", "כא,", "יד)", "אלמנה", "וגרושה", "לא", "יקח", "ותנן", "כל", "מקום", "שיש", "קדושין", "ויש", "עבירה", "הולד", "הולך", "אחר", "הפגום"]
def paragraph20 : List String := ["שאני", "הכא", "דאמר", "קרא", "(ויקרא", "כא,", "טו)", "לא", "יחלל", "זרעו"]
def paragraph21 : List String := ["ולאביי", "נימא", "קרא", "לא", "יחל", "מאי", "לא", "יחלל", "אחד", "לו", "ואחד", "לה"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev effective (generallyEffective exception : Bool) := generallyEffective || exception
abbrev profanations (extended : Bool) := (true,extended)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 34).take 1 = ["ולאביי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 9).take 4 = ["אלמנה", "וגרושה", "לא", "יקח"] ∧
     (words.drop 14).take 6 = ["כל", "מקום", "שיש", "קדושין", "ויש", "עבירה"] ∧
     (words.drop 31).take 3 = ["לא", "יחלל", "זרעו"]) ∧
    (effective g true = true ∧ effective g false = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 34).take 12 = ["ולאביי", "נימא", "קרא", "לא", "יחל", "מאי", "לא", "יחלל", "אחד", "לו", "ואחד", "לה"]) ∧
    (profanations false = (true,false) ∧ profanations true = (true,true)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwoEffectsOfProfanation
