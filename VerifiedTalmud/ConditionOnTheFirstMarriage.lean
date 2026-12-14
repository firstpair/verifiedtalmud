import VerifiedTalmud.Catalog
/-! 18b:10–11. The flag records whether defilement in that period would forbid her to him. She would have been forbidden, so the flag is true. -/
namespace Talmud.ConditionOnTheFirstMarriage
open Catalog

def paragraph10 : List String := ["בעי", "רבי", "ירמיה", "מהו", "שיתנה", "אדם", "על", "נישואין", "הראשונים", "על", "נישואי", "אחיו", "מהו"]
def paragraph11 : List String := ["ת\"ש", "זה", "הכלל", "כל", "שתיבעל", "ולא", "תהא", "אסורה", "לו", "לא", "היה", "מתנה", "עמה", "הא", "אסירה", "ה\"נ", "דמתנה", "ש\"מ"]

def words : List String := paragraph10 ++ paragraph11
abbrev stipulated (forbiddenIfDefiled : Bool) := forbiddenIfDefiled

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 1).take 2 = ["רבי", "ירמיה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 3).take 6 = ["מהו", "שיתנה", "אדם", "על", "נישואין", "הראשונים"]) ∧
    (stipulated f = false ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 26).take 2 = ["הא", "אסירה"]) ∧
    (stipulated true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConditionOnTheFirstMarriage
