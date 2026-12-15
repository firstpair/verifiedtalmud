import VerifiedTalmud.Catalog
/-! 43a:3–4. The flags mark a house-born slave and one worth money. Rabbi Abba: a slave bought with money eats teruma, so a house-born one does all the more. Same flags. A house-born slave eats even if worth nothing; a bought one is considered only with money’s worth. -/
namespace Talmud.HouseBornSlaveEatsTeruma
open Catalog

def paragraph3 : List String := ["אמר", "ר'", "אבא", "ת\"ש", "(ויקרא", "כב,", "יא)", "ויליד", "בית", "מה", "תלמוד", "לומר", "אם", "קנין", "כסף", "אוכל", "יליד", "בית", "לא", "כ\"ש"]
def paragraph4 : List String := ["אילו", "כן", "הייתי", "אומר", "מה", "קנין", "כסף", "שיש", "בו", "שוה", "כסף", "אוכל", "אף", "יליד", "בית", "שיש", "בו", "שוה", "כסף", "אוכל", "ומנין", "שאע\"פ", "שאינו", "שוה", "כלום", "ת\"ל", "יליד", "בית", "מכל", "מקום"]

def words : List String := paragraph3 ++ paragraph4
abbrev eatsTeruma (houseBorn worthMoney : Bool) : Bool := houseBorn || worthMoney

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 2).take 1 = ["אבא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 12).take 8 = ["אם", "קנין", "כסף", "אוכל", "יליד", "בית", "לא", "כ\"ש"]) ∧
    (eatsTeruma true w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 45).take 5 = ["ת\"ל", "יליד", "בית", "מכל", "מקום"]) ∧
    (eatsTeruma false w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.HouseBornSlaveEatsTeruma
