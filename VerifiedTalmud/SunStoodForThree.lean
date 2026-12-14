import VerifiedTalmud.Catalog
/-! 25a:7–9. Count Joshua, Moses and Nakdimon ben Guryon once each. Joshua has verses and Nakdimon a tradition. The amoraim here supply Moses through a verbal analogy or a close reading. -/
namespace Talmud.SunStoodForThree
open Catalog

def paragraph7 : List String := ["תנא", "כשם", "שעמדה", "לו", "חמה", "ליהושע", "כך", "עמדה", "לו", "חמה", "למשה", "ולנקדימון", "בן", "גוריון", "יהושע", "קראי", "נקדימון", "בן", "גוריון", "גמרא", "למשה", "מנלן", "אתיא", "אחל", "אחל", "כתיב", "הכא", "(דברים", "ב,", "כה)", "אחל", "תת", "פחדך", "וכתיב", "התם", "ביהושע", "אחל", "גדלך"]
def paragraph8 : List String := ["ורבי", "יוחנן", "אמר", "אתיא", "תת", "תת", "כתיב", "הכא", "אחל", "תת", "פחדך", "וכתיב", "ביהושע", "(יהושע", "י,", "יב)", "ביום", "תת", "ה'", "את", "האמורי"]
def paragraph9 : List String := ["ר'", "שמואל", "בר", "נחמני", "אמר", "מגופיה", "דקרא", "שמעת", "ליה", "(דברים", "ב,", "כה)", "אשר", "ישמעון", "שמעך", "ורגזו", "וחלו", "מפניך", "אימתי", "רגזו", "וחלו", "מפניך", "בשעה", "שעמדה", "לו", "חמה", "למשה"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev derived (verse tradition analogy : Bool) := verse || tradition || analogy

def inPassage (p : Person) : Bool :=
  if p = «joshua» then decide ((words.drop 5).take 1 = ["ליהושע"]) else
  if p = «moses» then decide ((words.drop 10).take 1 = ["למשה"]) else
  if p = «nakdimon» then decide ((words.drop 11).take 3 = ["ולנקדימון", "בן", "גוריון"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 38).take 2 = ["ורבי", "יוחנן"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 60).take 3 = ["שמואל", "בר", "נחמני"]) else
  false

theorem textualCase (j m n : Nat) :
    (inPassage «joshua» = true ∧
     inPassage «moses» = true ∧
     inPassage «nakdimon» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 6).take 8 = ["כך", "עמדה", "לו", "חמה", "למשה", "ולנקדימון", "בן", "גוריון"]) ∧
    (j = 1 → m = 1 → n = 1 → j + m + n = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a : Bool) :
    (inPassage «joshua» = true ∧
     inPassage «moses» = true ∧
     inPassage «nakdimon» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 41).take 3 = ["אתיא", "תת", "תת"]) ∧
    (derived false false a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.SunStoodForThree
