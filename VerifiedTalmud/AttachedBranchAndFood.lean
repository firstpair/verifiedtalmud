import VerifiedTalmud.Catalog
/-! 129b:2–5. The flag marks a branch that can still live. The flag marks food that one may give others to eat. -/
namespace Talmud.AttachedBranchAndFood
open Catalog

def paragraph2 : List String := ["אמר", "ליה", "רבי", "זירא", "לרבי", "אסי", "דילמא", "טעמא", "דרבי", "שמעון", "התם", "הואיל", "ומעורה", "מעורה"]
def paragraph3 : List String := ["דתניא", "יחור", "של", "תאנה", "שנפשח", "ומעורה", "בקליפה", "ר'", "יהודה", "מטהר", "וחכמים", "אומרים", "אם", "יכול", "לחיות", "טהור", "ואם", "לאו", "טמא", "ואמרינן", "לך", "מאי", "טעמא", "דרבי", "יהודה", "ואמרת", "לן", "הואיל", "ומעורה", "מעורה"]
def paragraph4 : List String := ["אמר", "ליה", "אמצעיתא", "נשחטה", "הבהמה", "הוכשרה", "בדמיה", "דברי", "ר'", "מאיר", "ר'", "שמעון", "אומר", "לא", "הוכשרו"]
def paragraph5 : List String := ["(אמר", "ר'", "אסי)", "אמר", "רבי", "יוחנן", "מאי", "טעמא", "דרבי", "שמעון", "אמר", "קרא", "(ויקרא", "יא,", "לד)", "מכל", "האוכל", "אשר", "יאכל", "אוכל", "שאתה", "יכול", "להאכילו", "לאחרים", "קרוי", "אוכל", "אוכל", "שאין", "אתה", "יכול", "להאכילו", "לאחרים", "אין", "קרוי", "אוכל"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev pure (canLive : Bool) := canLive
abbrev food (feedable : Bool) := feedable

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 3).take 1 = ["זירא"]) else
  if p = «rabbi-assi» then decide ((words.drop 5).take 1 = ["אסי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 37).take 2 = ["דרבי", "יהודה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 64).take 1 = ["יוחנן"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 26).take 7 = ["אם", "יכול", "לחיות", "טהור", "ואם", "לאו", "טמא"]) ∧
    (pure c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 78).take 7 = ["אוכל", "שאתה", "יכול", "להאכילו", "לאחרים", "קרוי", "אוכל"] ∧
     (words.drop 85).take 9 = ["אוכל", "שאין", "אתה", "יכול", "להאכילו", "לאחרים", "אין", "קרוי", "אוכל"]) ∧
    (food f = false ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.AttachedBranchAndFood
