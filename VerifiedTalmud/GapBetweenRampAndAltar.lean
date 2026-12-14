import VerifiedTalmud.Catalog
/-! 62b:10–13. The first flag marks blood, the second a gap between ramp and altar. The verse joins flesh and blood, so with a gap the flesh too is thrown. Rabbi Yosei, who is asked, and Rabbi Shimon ben Yoḥai, written as an abbreviation, are not named. As a space of ground separates in the case of the blood, so it does for the flesh. -/
namespace Talmud.GapBetweenRampAndAltar
open Catalog

def paragraph10 : List String := ["שאל", "רבי", "שמעון", "בן", "יוסי", "בן", "לקוניא", "את", "ר'", "יוסי", "אומר", "היה", "ר\"ש", "בן", "יוחי", "אויר", "יש", "בין", "כבש", "למזבח", "אמר", "לו", "ואתה", "אי", "אתה", "אומר", "כן", "והלא", "כבר", "נאמר", "(דברים", "יב,", "כז)", "ועשית", "עולותיך", "הבשר", "והדם", "מה", "דם", "בזריקה", "אף", "בשר", "בזריקה"]
def paragraph11 : List String := ["אמר", "לו", "שאני", "אומר", "עומד", "בצד", "מערכה", "וזורק"]
def paragraph12 : List String := ["א\"ל", "כשהוא", "זורק", "למערכה", "דלוקה", "הוא", "זורק", "או", "למערכה", "שאינה", "דלוקה", "הוא", "זורק", "הוי", "אומר", "למערכה", "דלוקה", "הוא", "זורק", "התם", "משום", "דלא", "אפשר"]
def paragraph13 : List String := ["רב", "פפא", "אמר", "כי", "דם", "מה", "דם", "אויר", "קרקע", "מפסיקו", "אף", "בשר", "אויר", "קרקע", "מפסיקו"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev thrown (isBlood gap : Bool) := isBlood || gap

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-r-yose-b-laqonya» then decide ((words.drop 2).take 5 = ["שמעון", "בן", "יוסי", "בן", "לקוניא"]) else
  if p = «rav-pappa» then decide ((words.drop 74).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-shimon-b-r-yose-b-laqonya» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 37).take 6 = ["מה", "דם", "בזריקה", "אף", "בשר", "בזריקה"]) ∧
    (thrown false true = true ∧ thrown true g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-shimon-b-r-yose-b-laqonya» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 79).take 10 = ["מה", "דם", "אויר", "קרקע", "מפסיקו", "אף", "בשר", "אויר", "קרקע", "מפסיקו"]) ∧
    (thrown false g = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.GapBetweenRampAndAltar
