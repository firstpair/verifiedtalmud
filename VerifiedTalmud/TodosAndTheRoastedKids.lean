import VerifiedTalmud.Catalog
/-! 53a:14. The first flag marks Todos himself, for whose sake the ban was withheld. The second flag marks food that resembles a sacred offering eaten outside the Temple, which is how the charge is corrected in the paragraph. -/
namespace Talmud.TodosAndTheRoastedKids
open Catalog

def words : List String := ["ובשר", "לא", "מיתיבי", "אמר", "ר'", "יוסי", "תודוס", "איש", "רומי", "הנהיג", "את", "בני", "רומי", "לאכול", "גדיים", "מקולסין", "בלילי", "פסחים", "שלחו", "לו", "אלמלא", "תודוס", "אתה", "גזרנו", "עליך", "נדוי", "שאתה", "מאכיל", "את", "ישראל", "קדשים", "בחוץ", "קדשים", "סלקא", "דעתך", "אלא", "אימא"]

abbrev banned (isTodos resemblesOffering : Bool) := resemblesOffering && !isTodos

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 5).take 1 = ["יוסי"]) else
  if p = «todos» then decide ((words.drop 6).take 1 = ["תודוס"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «todos» = true ∧
     (words.drop 20).take 6 = ["אלמלא", "תודוס", "אתה", "גזרנו", "עליך", "נדוי"]) ∧
    (banned true r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (t r : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «todos» = true ∧
     (words.drop 13).take 5 = ["לאכול", "גדיים", "מקולסין", "בלילי", "פסחים"]) ∧
    (banned t r = true ↔ r = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases r <;> decide

end Talmud.TodosAndTheRoastedKids
