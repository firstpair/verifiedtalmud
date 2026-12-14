import VerifiedTalmud.Catalog
/-! 8a:10–12. The first flag says the offering is brought for a sin, the second that it is brought for impurity alone. The goat atones for “all their sins”, not for every impurity, and the woman after childbirth brings her offering for impurity. The first flag says the view is Rabbi Shimon ben Yoḥai’s. For him her offering also answers a sin, so the exclusion by impurity does not reach her; the Gemara says he follows his own view that the case is decided from its place. -/
namespace Talmud.AllTheirSinsNotAllTheirImpurities
open Catalog

def paragraph10 : List String := ["אימא", "יולדת", "דחלק", "דמייתא", "עולה", "ויורד", "אמר", "רב", "הושעיא", "(ויקרא", "טז,", "טז)", "לכל", "חטאתם", "ולא", "לכל", "טומאתם"]
def paragraph11 : List String := ["ולר'", "שמעון", "בן", "יוחאי", "דאמר", "יולדת", "נמי", "חוטאת", "היא", "מאי", "איכא", "למימר", "רבי", "שמעון", "לטעמיה", "דאמר", "ממקומו", "הוא", "מוכרע"]
def paragraph12 : List String := ["אימא", "מצורע", "אמר", "רב", "הושעיא", "לכל", "חטאתם", "ולא", "לכל", "טומאתם"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev atones (sin impurityOnly : Bool) : Bool := sin && !impurityOnly
abbrev woman (followsShimon impurityOnly : Bool) : Bool := followsShimon || !impurityOnly

def inPassage (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((words.drop 6).take 3 = ["אמר", "רב", "הושעיא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 17).take 4 = ["ולר'", "שמעון", "בן", "יוחאי"]) else
  false

theorem textualCase (s i : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 5 = ["לכל", "חטאתם", "ולא", "לכל", "טומאתם"]) ∧
    (atones s i = true ↔ s = true ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 21).take 5 = ["דאמר", "יולדת", "נמי", "חוטאת", "היא"]) ∧
    (woman true i = true ∧ woman false true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.AllTheirSinsNotAllTheirImpurities
