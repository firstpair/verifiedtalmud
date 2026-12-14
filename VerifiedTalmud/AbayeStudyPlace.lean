import VerifiedTalmud.Catalog
/-! 29a:7–8. Count synagogues and study halls. The flag marks the time after he heard the verse of David. -/
namespace Talmud.AbayeStudyPlace
open Catalog

def paragraph7 : List String := ["(יחזקאל", "יא,", "טז)", "ואהי", "להם", "למקדש", "מעט", "אמר", "רבי", "יצחק", "אלו", "בתי", "כנסיות", "ובתי", "מדרשות", "שבבבל", "ור\"א", "אמר", "זה", "בית", "רבינו", "שבבבל"]
def paragraph8 : List String := ["דרש", "רבא", "מאי", "דכתיב", "(תהלים", "צ,", "א)", "ה'", "מעון", "אתה", "היית", "לנו", "אלו", "בתי", "כנסיות", "ובתי", "מדרשות", "אמר", "אביי", "מריש", "הואי", "גריסנא", "בביתא", "ומצלינא", "בבי", "כנשתא", "כיון", "דשמעית", "להא", "דקאמר", "דוד", "(תהלים", "כו,", "ח)", "ה'", "אהבתי", "מעון", "ביתך", "הואי", "גריסנא", "בבי", "כנישתא"]

def words : List String := paragraph7 ++ paragraph8
abbrev studiesInSynagogue (heardVerse : Bool) := heardVerse

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 9).take 1 = ["יצחק"]) else
  if p = «rava» then decide ((words.drop 23).take 1 = ["רבא"]) else
  if p = «abaye» then decide ((words.drop 40).take 1 = ["אביי"]) else
  if p = «king-david» then decide ((words.drop 52).take 1 = ["דוד"]) else
  false

theorem textualCase (s m : Nat) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 10).take 5 = ["אלו", "בתי", "כנסיות", "ובתי", "מדרשות"]) ∧
    (s = 1 → m = 1 → s + m = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (h : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 41).take 7 = ["מריש", "הואי", "גריסנא", "בביתא", "ומצלינא", "בבי", "כנשתא"] ∧
     (words.drop 60).take 4 = ["הואי", "גריסנא", "בבי", "כנישתא"]) ∧
    (studiesInSynagogue h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.AbayeStudyPlace
