import VerifiedTalmud.Catalog
/-! 76b:3–5. Restrict the universe to wine and the contrasting class of sweet foods in the baraita. Contrast the final scriptural interpretation with the ordinary usage stipulated for this vow. -/
namespace Talmud.TiroshInVowsAndScripture
open Catalog

def paragraph3 : List String := ["ותירוש", "חמרא", "הוא", "והתניא", "הנודר", "מן", "התירוש", "אסור", "בכל", "מיני", "מתיקה", "ומותר", "ביין", "ולאו", "חמרא", "הוא", "והכתיב", "(זכריה", "ט,", "יז)", "ותירוש", "ינובב", "בתולות", "דבר", "הבא", "מן", "התירוש", "ינובב", "בתולות"]
def paragraph4 : List String := ["והכתיב", "(משלי", "ג,", "י)", "ותירוש", "יקביך", "יפרוצו", "דבר", "הבא", "מן", "התירוש", "יקביך", "יפרוצו"]
def paragraph5 : List String := ["והא", "כתיב", "(הושע", "ד,", "יא)", "זנות", "ויין", "ותירוש", "יקח", "לב", "אלא", "דכולי", "עלמא", "תירוש", "חמרא", "הוא", "ובנדרים", "הלך", "אחר", "לשון", "בני", "אדם"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev denotes (vow wine : Bool) := if vow then !wine else wine
abbrev vowExcluded (wine : Bool) := denotes true wine

def inPassage (p : Person) : Bool :=
  if p = «zechariah» then decide ((words.drop 17).take 1 = ["(זכריה"]) else
  if p = «hoshea-(the-prophet)» then decide ((words.drop 44).take 1 = ["(הושע"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «zechariah» = true ∧
     inPassage «hoshea-(the-prophet)» = true ∧
     (words.drop 4).take 9 = ["הנודר", "מן", "התירוש", "אסור", "בכל", "מיני", "מתיקה", "ומותר", "ביין"]) ∧
    (vowExcluded w = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «zechariah» = true ∧
     inPassage «hoshea-(the-prophet)» = true ∧
     (words.drop 52).take 12 = ["אלא", "דכולי", "עלמא", "תירוש", "חמרא", "הוא", "ובנדרים", "הלך", "אחר", "לשון", "בני", "אדם"]) ∧
    (denotes false w = !vowExcluded w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TiroshInVowsAndScripture
