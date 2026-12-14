import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 66b:2–3. The flag marks the stipulated time. Rav Ashi replies that everything takes effect in its time and not otherwise. -/
namespace Talmud.AsmakhtaInItsTime
open Catalog

def paragraph2 : List String := ["א\"ל", "מר", "ינוקא", "ומר", "קשישא", "בני", "דרב", "חסדא", "לרב", "אשי", "הכי", "אמרי", "נהרדעאי", "משמיה", "דרב", "נחמן", "האי", "אסמכתא", "בזמניה", "קניא", "בלא", "זמניה", "לא", "קניא"]
def paragraph3 : List String := ["א\"ל", "כל", "מידי", "בזמניה", "קני", "בלא", "זמניה", "לא", "קני"]

def words : List String := paragraph2 ++ paragraph3
abbrev acquires (inTime : Bool) := inTime
abbrev ordinary (inTime : Bool) := inTime

def inPassage (p : Person) : Bool :=
  if p = «mar-yanuka» then decide ((words.drop 1).take 2 = ["מר", "ינוקא"]) else
  if p = «mar-keshisha-son-of-rav-hisda» then decide ((words.drop 3).take 2 = ["ומר", "קשישא"]) else
  if p = «rav-chisda» then decide ((words.drop 7).take 1 = ["חסדא"]) else
  if p = «rav-ashi» then decide ((words.drop 9).take 1 = ["אשי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 15).take 1 = ["נחמן"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «mar-yanuka» = true ∧
     inPassage «mar-keshisha-son-of-rav-hisda» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 16).take 8 = ["האי", "אסמכתא", "בזמניה", "קניא", "בלא", "זמניה", "לא", "קניא"]) ∧
    (acquires t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «mar-yanuka» = true ∧
     inPassage «mar-keshisha-son-of-rav-hisda» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 25).take 8 = ["כל", "מידי", "בזמניה", "קני", "בלא", "זמניה", "לא", "קני"]) ∧
    (acquires t = ordinary t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.AsmakhtaInItsTime
