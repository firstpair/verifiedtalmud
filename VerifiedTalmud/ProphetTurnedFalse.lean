import VerifiedTalmud.Catalog
/-! 90a:11–13. The flags record truthfulness at the beginning and at the end. A true flag would compare the witnesses to her. The verse is read as comparing them to the man. -/
namespace Talmud.ProphetTurnedFalse
open Catalog

def paragraph11 : List String := ["תניא", "א\"ר", "עקיבא", "חס", "ושלום", "שהקדוש", "ב\"ה", "מעמיד", "חמה", "לעוברי", "רצונו", "אלא", "כגון", "חנניה", "בן", "עזור", "שמתחלתו", "נביא", "אמת", "ולבסוף", "נביא", "שקר:"]
def paragraph12 : List String := ["וזוממי", "בת", "כהן:", "מנהני", "מילי", "אמר", "רב", "אחא", "בריה", "דרב", "איקא", "דתניא", "ר'", "יוסי", "אומר", "מה", "ת\"ל", "(דברים", "יט,", "יט)", "ועשיתם", "לו", "כאשר", "זמם", "לעשות", "לאחיו", "לפי", "שכל", "המזוממין", "שבתורה", "זוממיהן", "ובועליהן", "כיוצא", "בהן"]
def paragraph13 : List String := ["בת", "כהן", "היא", "בשריפה", "ואין", "בועלה", "בשריפה", "זוממין", "איני", "יודע", "אם", "לו", "הוקשו", "אם", "לה", "הוקשו", "כשהוא", "אומר", "לעשות", "לאחיו", "לאחיו", "ולא", "לאחותו:"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev trueThenFalse (first last : Bool) := first && !last
abbrev witnessBurned (comparedToHer : Bool) := comparedToHer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 2).take 1 = ["עקיבא"]) else
  if p = «hanania-b-azzur» then decide ((words.drop 13).take 3 = ["חנניה", "בן", "עזור"]) else
  if p = «rav-aha-b-rav-iqa» then decide ((words.drop 29).take 4 = ["אחא", "בריה", "דרב", "איקא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 35).take 2 = ["יוסי", "אומר"]) else
  false

theorem textualCase (f l : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «hanania-b-azzur» = true ∧
     inPassage «rav-aha-b-rav-iqa» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 16).take 6 = ["שמתחלתו", "נביא", "אמת", "ולבסוף", "נביא", "שקר:"]) ∧
    (trueThenFalse f l = true ↔ f = true ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases l <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «hanania-b-azzur» = true ∧
     inPassage «rav-aha-b-rav-iqa» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 56).take 7 = ["בת", "כהן", "היא", "בשריפה", "ואין", "בועלה", "בשריפה"] ∧
     (words.drop 76).take 3 = ["לאחיו", "ולא", "לאחותו:"]) ∧
    (witnessBurned c = false ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ProphetTurnedFalse
