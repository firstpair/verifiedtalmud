import VerifiedTalmud.Catalog
/-! 13a:7–8. The first flag records familiarity between the two; the second a change from normal conduct. There is familiarity but no change, so the comparison fails. The verse juxtaposes a nidda with a neighbour’s wife, with whom lying clothed is forbidden. The flags record a neighbour’s wife and a nidda. -/
namespace Talmud.NiddaLikeANeighboursWife
open Catalog

def paragraph7 : List String := ["ת\"ש", "לא", "יאכל", "הזב", "עם", "הזבה", "משום", "הרגל", "עבירה", "ה\"נ", "דיעות", "איכא", "שינוי", "ליכא"]
def paragraph8 : List String := ["ת\"ש", "(יחזקאל", "יח,", "ו)", "אל", "ההרים", "לא", "אכל", "ועיניו", "לא", "נשא", "אל", "גלולי", "בית", "ישראל", "ואת", "אשת", "רעהו", "לא", "טמא", "ואל", "אשה", "נדה", "לא", "יקרב", "מקיש", "אשה", "נדה", "לאשת", "רעהו", "מה", "אשת", "רעהו", "הוא", "בבגדו", "והיא", "בבגדה", "אסור", "אף", "אשתו", "נדה", "הוא", "בבגדו", "והיא", "בבגדה", "אסור", "ש\"מ"]

def words : List String := paragraph7 ++ paragraph8
abbrev riskOfHabit (familiar change : Bool) := familiar && !change
abbrev clothedForbidden (neighboursWife nidda : Bool) := neighboursWife || nidda

theorem textualCase (c : Bool) :
    ((words.drop 1).take 8 = ["לא", "יאכל", "הזב", "עם", "הזבה", "משום", "הרגל", "עבירה"]) ∧
    (riskOfHabit true c = !c ∧ riskOfHabit false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (n : Bool) :
    ((words.drop 39).take 5 = ["מקיש", "אשה", "נדה", "לאשת", "רעהו"]) ∧
    (clothedForbidden false n = n ∧ clothedForbidden true n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.NiddaLikeANeighboursWife
