import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 6b:2–3. The flags denote closure under each account’s own wording. Compare premises alone, without inferring a converse about closed gates. With closure recorded separately in the two cities, one premise alone holds exactly when the closure flags differ. -/
namespace Talmud.YohananJerusalemGates
open Catalog

def paragraph2 : List String := ["וכי", "תימא", "בכך", "הוא", "דלא", "מיערבא", "הא", "בדלתות", "מיערבא", "והאמר", "רבה", "בר", "בר", "חנה", "אמר", "רבי", "יוחנן", "ירושלים", "אילמלא", "דלתותיה", "ננעלות", "בלילה", "חייבין", "עליה", "משום", "רשות", "הרבים"]
def paragraph3 : List String := ["ואמר", "עולא", "הני", "אבולי", "דמחוזא", "אילמלא", "דלתותיהן", "ננעלות", "חייבין", "עליהן", "משום", "רה\"ר"]

def words : List String := paragraph2 ++ paragraph3
abbrev citedPremises (jerusalem mahoza : Bool) := !jerusalem && !mahoza

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 16).take 1 = ["יוחנן"]) else
  if p = «ulla» then decide ((words.drop 28).take 1 = ["עולא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((paragraph2.drop 10).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  false

theorem textualCase (j m : Bool) :
    (participant «rabbah-bar-bar-chanah» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 14).take 8 = ["אמר", "רבי", "יוחנן", "ירושלים", "אילמלא", "דלתותיה", "ננעלות", "בלילה"] ∧
     (words.drop 27).take 5 = ["ואמר", "עולא", "הני", "אבולי", "דמחוזא"]) ∧
    (citedPremises j m = true ↔ j = false ∧ m = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases j <;> cases m <;> decide

theorem consequence (j m : Bool) :
    (participant «rabbah-bar-bar-chanah» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 32).take 7 = ["אילמלא", "דלתותיהן", "ננעלות", "חייבין", "עליהן", "משום", "רה\"ר"]) ∧
    (((!j || !m) = true ∧ citedPremises j m = false) ↔ j ≠ m)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases j <;> cases m <;> decide

end Talmud.YohananJerusalemGates
