import VerifiedTalmud.Catalog
/-! 7a:5–6. The flags say whether the mother and the sire are kosher. A non-kosher animal born of a kosher mother and kosher sire; the sire must be kosher too. -/
namespace Talmud.OneSignFromAKosherPair
open Catalog

def paragraph5 : List String := ["ת\"ש", "(ויקרא", "יא,", "ד)", "אך", "את", "זה", "לא", "תאכלו", "ממעלי", "הגרה", "וממפריסי", "הפרסה", "זה", "אי", "אתה", "אוכל", "אבל", "אתה", "אוכל", "הבא", "בסימן", "אחד"]
def paragraph6 : List String := ["ואי", "זה", "זה", "הבא", "בסימן", "אחד", "זה", "טמא", "הנולד", "מן", "הטהור", "ועבורו", "מן", "הטהור"]

def words : List String := paragraph5 ++ paragraph6
abbrev permitted2415 (motherKosher fatherKosher : Bool) : Bool := motherKosher && fatherKosher

theorem textualCase  :
    ((words.drop 17).take 6 = ["אבל", "אתה", "אוכל", "הבא", "בסימן", "אחד"]) ∧
    (permitted2415 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    ((words.drop 29).take 8 = ["זה", "טמא", "הנולד", "מן", "הטהור", "ועבורו", "מן", "הטהור"]) ∧
    (permitted2415 true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.OneSignFromAKosherPair
