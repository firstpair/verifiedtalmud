import VerifiedTalmud.Catalog
/-! 15a:4–6. There are twelve tribes and one is impure. A true flag would let a communal offering be divided. Rabbi Yoḥanan calls the rule that it is not divided a fixed tradition of Rabbi Yehuda. -/
namespace Talmud.CommunalOfferingNotDivided
open Catalog

def paragraph4 : List String := ["ועוד", "אמר", "רב", "אשי", "ת\"ש", "ר'", "יהודה", "אומר", "אפילו", "שבט", "אחד", "טמא", "וכל", "השבטים", "טהורין", "יעשו", "בטומאה", "לפי", "שאין", "קרבנות", "ציבור", "חלוק", "והכא", "מאי", "הציץ", "מרצה", "איכא"]
def paragraph5 : List String := ["ועוד", "האמר", "רבינא", "ת\"ש", "נטמאת", "אחת", "מן", "החלות", "או", "אחת", "מן", "הסדרין", "רבי", "יהודה", "אומר", "שניהם", "יצאו", "לבית", "השריפה", "לפי", "שאין", "קרבן", "ציבור", "חלוק", "וחכמים", "אומרים", "הטמא", "בטומאתו", "והטהור", "יאכל"]
def paragraph6 : List String := ["ואם", "איתא", "לפי", "שאין", "הציץ", "מרצה", "על", "אכילות", "מיבעי", "ליה", "אלא", "א\"ר", "יוחנן", "למוד", "ערוך", "הוא", "בפיו", "של", "רבי", "יהודה", "שאין", "קרבן", "ציבור", "חלוק:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev bothBurned (divisible : Bool) := !divisible

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 3 = ["אמר", "רב", "אשי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 39).take 4 = ["רבי", "יהודה", "אומר", "שניהם"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 69).take 2 = ["יוחנן", "למוד"]) else
  false

theorem textualCase (t i : Nat) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 9 = ["אפילו", "שבט", "אחד", "טמא", "וכל", "השבטים", "טהורין", "יעשו", "בטומאה"]) ∧
    (t = 12 → i = 1 → t - i = 11) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 42).take 9 = ["שניהם", "יצאו", "לבית", "השריפה", "לפי", "שאין", "קרבן", "ציבור", "חלוק"]) ∧
    (bothBurned d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.CommunalOfferingNotDivided
