import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 3a:6–7. The flags mark the Writings and their containing the date of the Messiah’s coming. The chain is Rav Ika bar Avin, Rav Ḥananel, Rav. It is raised against crediting the translation of the Torah to Onkelos the convert. -/
namespace Talmud.TranslationOfTheTorahForgotten
open Catalog

def paragraph6 : List String := ["ועוד", "ביקש", "לגלות", "תרגום", "של", "כתובים", "יצתה", "בת", "קול", "ואמרה", "לו", "דייך", "מ\"ט", "משום", "דאית", "ביה", "קץ", "משיח"]
def paragraph7 : List String := ["ותרגום", "של", "תורה", "אונקלוס", "הגר", "אמרו", "והא", "אמר", "רב", "איקא", "בר", "אבין", "אמר", "רב", "חננאל", "אמר", "רב", "מאי", "דכתיב", "(נחמיה", "ח,", "ח)", "ויקראו", "בספר", "תורת", "האלהים", "מפורש", "ושום", "שכל", "ויבינו", "במקרא", "ויקראו", "בספר", "תורת", "האלהים", "זה", "מקרא", "מפורש", "זה", "תרגום"]

def words : List String := paragraph6 ++ paragraph7
abbrev withheld (isWritings revealsEnd : Bool) := isWritings && revealsEnd
abbrev citedFrom (p : Person) : Option Person := if p = «rav-ika-b-avin» then some «rav-chananel» else if p = «rav-chananel» then some «rav» else none

def inPassage (p : Person) : Bool :=
  if p = «onkelos» then decide ((words.drop 21).take 2 = ["אונקלוס", "הגר"]) else
  if p = «rav-ika-b-avin» then decide ((words.drop 27).take 3 = ["איקא", "בר", "אבין"]) else
  if p = «rav-chananel» then decide ((words.drop 31).take 2 = ["רב", "חננאל"]) else
  if p = «rav» then decide ((words.drop 32).take 3 = ["חננאל", "אמר", "רב"]) else
  false

theorem textualCase (w e : Bool) :
    (inPassage «onkelos» = true ∧
     inPassage «rav-ika-b-avin» = true ∧
     inPassage «rav-chananel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 13).take 5 = ["משום", "דאית", "ביה", "קץ", "משיח"]) ∧
    (withheld w e = true ↔ w = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases e <;> decide

theorem consequence  :
    (inPassage «onkelos» = true ∧
     inPassage «rav-ika-b-avin» = true ∧
     inPassage «rav-chananel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 18).take 6 = ["ותרגום", "של", "תורה", "אונקלוס", "הגר", "אמרו"]) ∧
    (citedFrom «rav-ika-b-avin» = some «rav-chananel» ∧ citedFrom «rav-chananel» = some «rav») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TranslationOfTheTorahForgotten
