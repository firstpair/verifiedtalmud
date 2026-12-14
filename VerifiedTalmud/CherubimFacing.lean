import VerifiedTalmud.Catalog
/-! 99a:6–7. The flag records that Israel does the will of God. Rabbi Yoḥanan and Rabbi Elazar hold the two readings, without saying who held which. Code facing the house as zero, facing each other as two and the turned stance that Onkelos describes as one. -/
namespace Talmud.CherubimFacing
open Catalog

def paragraph6 : List String := ["כיצד", "הן", "עומדין", "רבי", "יוחנן", "ור'", "אלעזר", "חד", "אמר", "פניהם", "איש", "אל", "אחיו", "וחד", "אמר", "פניהם", "לבית", "ולמ\"ד", "פניהם", "איש", "אל", "אחיו", "הא", "כתיב", "(דברי", "הימים", "ב", "ג,", "יג)", "ופניהם", "לבית", "לא", "קשיא", "כאן", "בזמן", "שישראל", "עושין", "רצונו", "של", "מקום", "כאן", "בזמן", "שאין", "ישראל", "עושין", "רצונו", "של", "מקום"]
def paragraph7 : List String := ["ולמ\"ד", "ופניהם", "לבית", "הא", "כתיב", "(שמות", "כה,", "כ)", "ופניהם", "איש", "אל", "אחיו", "דמצדדי", "אצדודי", "דתניא", "אונקלוס", "הגר", "אמר", "כרובים", "(דברי", "הימים", "ב", "ג,", "י)", "מעשה", "צעצועים", "הן", "ומצודדים", "פניהם", "כתלמיד", "הנפטר", "מרבו:"]

def words : List String := paragraph6 ++ paragraph7
abbrev faceEachOther (doWill : Bool) := doWill

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 1 = ["יוחנן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 6).take 1 = ["אלעזר"]) else
  if p = «onkelos» then decide ((words.drop 63).take 1 = ["אונקלוס"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «onkelos» = true ∧
     (words.drop 33).take 15 = ["כאן", "בזמן", "שישראל", "עושין", "רצונו", "של", "מקום", "כאן", "בזמן", "שאין", "ישראל", "עושין", "רצונו", "של", "מקום"]) ∧
    (faceEachOther w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (h e s : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «onkelos» = true ∧
     (words.drop 56).take 6 = ["ופניהם", "איש", "אל", "אחיו", "דמצדדי", "אצדודי"]) ∧
    (h = 0 → e = 2 → s = 1 → h < s ∧ s < e) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.CherubimFacing
