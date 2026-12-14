import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 28b:6–7. The verse “from the cattle” excludes the worshipped animal, and with it its coating; the first flag marks that exclusion, the second the command to destroy all made for idols. “Destroy their name” covers everything made for idols, so the coating would be forbidden even without the verse. -/
namespace Talmud.CoatingOfAWorshippedAnimal
open Catalog

def paragraph6 : List String := ["אני", "אקיימנו", "לא", "תחמוד", "כסף", "וזהב", "בדבר", "שאין", "בו", "רוח", "חיים", "אבל", "בדבר", "שיש", "בו", "רוח", "חיים", "הואיל", "והן", "מותר", "יכול", "יהא", "ציפוי", "מותר", "ת\"ל", "מן", "הבקר", "להוציא", "את", "הנעבד"]
def paragraph7 : List String := ["מתקיף", "לה", "רב", "חנניא", "טעמא", "דמעטי'", "קרא", "הא", "לא", "מעטי'", "קרא", "ציפוי", "מותר", "והכתיב", "(דברים", "יב,", "ג)", "ואבדתם", "את", "שמם", "כל", "העשוי", "לשמם"]

def words : List String := paragraph6 ++ paragraph7
abbrev coatingForbidden (verseExcludes destroyAll : Bool) := verseExcludes || destroyAll

def inPassage (p : Person) : Bool :=
  if p = «rav-hananya» then decide ((words.drop 32).take 3 = ["רב", "חנניא", "טעמא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-hananya» = true ∧
     (words.drop 12).take 5 = ["בדבר", "שיש", "בו", "רוח", "חיים"]) ∧
    (coatingForbidden true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (v : Bool) :
    (inPassage «rav-hananya» = true ∧
     (words.drop 47).take 6 = ["ואבדתם", "את", "שמם", "כל", "העשוי", "לשמם"]) ∧
    (coatingForbidden v true = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.CoatingOfAWorshippedAnimal
