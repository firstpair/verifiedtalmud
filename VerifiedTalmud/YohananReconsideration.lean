import VerifiedTalmud.Catalog
/-! 42b:3–4. Count both uses of the negative abbreviation in the response about Rabbi Yoḥanan’s position. Check that the report precedes the denial and that the question comparing two with one comes afterward. -/
namespace Talmud.YohananReconsideration
open Catalog

def paragraph3 : List String := ["תהי", "בה", "ר'", "יוחנן", "מאן", "דלא", "חש", "לתנא", "קמא", "ולרבי", "ישמעאל", "ולימא", "רבי", "יוחנן", "נמי", "מאן", "דלא", "חש", "לרבנן", "בתראי", "דא\"ר", "חסדא", "מחלוקת", "באנדרוגינוס", "אבל", "בטומטום", "דברי", "הכל", "ספיקא"]
def paragraph4 : List String := ["רבי", "יוחנן", "לא", "ס\"ל", "דרב", "חסדא", "אי", "לא", "ס\"ל", "לימא", "הוא", "דאמר", "כרבנן", "בתראי", "הכי", "נמי", "קאמר", "מאן", "שביק", "תרי", "ועביד", "כחד"]

def words : List String := paragraph3 ++ paragraph4
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 31).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 1 = ["יוחנן"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 9).take 2 = ["ולרבי", "ישמעאל"]) else
  if p = «rav-chisda» then decide ((words.drop 21).take 1 = ["חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 29).take 6 = ["רבי", "יוחנן", "לא", "ס\"ל", "דרב", "חסדא"] ∧
     (words.drop 35).take 3 = ["אי", "לא", "ס\"ל"]) ∧
    (hits.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 20).take 4 = ["דא\"ר", "חסדא", "מחלוקת", "באנדרוגינוס"] ∧
     (words.drop 46).take 5 = ["מאן", "שביק", "תרי", "ועביד", "כחד"]) ∧
    (22 < hits.headD 0 ∧ hits.reverse.headD 0 < 46) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YohananReconsideration
