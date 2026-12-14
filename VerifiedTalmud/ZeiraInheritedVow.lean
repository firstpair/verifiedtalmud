import VerifiedTalmud.Catalog
/-! 6b:12–13. Compare a test requiring a personal vow in addition to a duty to bring with one requiring only the duty. Under the personal reading, absence of a personal vow excludes the heir from the delay rule without deciding the separate duty to bring. -/
namespace Talmud.ZeiraInheritedVow
open Catalog

def paragraph12 : List String := ["בעי", "ר'", "זירא", "יורש", "מהו", "בבל", "תאחר", "(דברים", "כג,", "כב)", "כי", "תדור", "נדר", "אמר", "רחמנא", "והא", "לא", "נדר", "או", "דלמא", "(דברים", "יב,", "ה)", "ובאת", "שמה", "והבאתם", "שמה", "והא", "מיחייב"]
def paragraph13 : List String := ["ת\"ש", "דתני", "רבי", "חייא", "(דברים", "כג,", "כב)", "מעמך", "פרט", "ליורש"]

def words : List String := paragraph12 ++ paragraph13
abbrev personal (vowed mustBring : Bool) := vowed && mustBring

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 2).take 1 = ["זירא"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 32).take 1 = ["חייא"]) else
  false

theorem textualCase (v b : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 0).take 7 = ["בעי", "ר'", "זירא", "יורש", "מהו", "בבל", "תאחר"] ∧
     (words.drop 15).take 3 = ["והא", "לא", "נדר"] ∧
     (words.drop 27).take 2 = ["והא", "מיחייב"]) ∧
    (personal v b ≠ b ↔ v = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 29).take 4 = ["ת\"ש", "דתני", "רבי", "חייא"] ∧
     (words.drop 36).take 3 = ["מעמך", "פרט", "ליורש"]) ∧
    (personal false b = false ∧ personal false (!b) = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ZeiraInheritedVow
