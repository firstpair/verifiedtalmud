import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 26b:3–4. Each of the two readings belongs to exactly one of the two. The paragraph does not say which, and Ulla’s reading stands apart. The following discussion tests each reading by its content, so the model stays symmetric between the two named sages. -/
namespace Talmud.FoundationsThreeReadings
open Catalog

def paragraph3 : List String := ["(ואומר)", "(תהלים", "יא,", "ג)", "כי", "השתות", "יהרסון", "צדיק", "מה", "פעל", "רב", "יהודה", "ורב", "עינא", "חד", "אמר", "אילו", "חזקיה", "וסיעתו", "נהרסים", "צדיק", "מה", "פעל", "וחד", "אמר", "אילו", "בית", "המקדש", "יהרס", "צדיק", "מה", "פעל", "ועולא", "אמר", "אילו", "מחשבותיו", "של", "אותו", "רשע", "אינן", "נהרסות", "צדיק", "מה", "פעל"]
def paragraph4 : List String := ["בשלמא", "למאן", "דאמר", "אילו", "מחשבותיו", "של", "אותו", "רשע", "היינו", "דכתיב", "כי", "השתות", "יהרסון"]

def words : List String := paragraph3 ++ paragraph4
abbrev fits (a b : Bool) := a != b

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 10).take 2 = ["רב", "יהודה"]) else
  if p = «rav-eina» then decide ((words.drop 13).take 1 = ["עינא"]) else
  if p = «ulla» then decide ((words.drop 32).take 1 = ["ועולא"]) else
  if p = «hezekiah» then decide ((words.drop 17).take 1 = ["חזקיה"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-eina» = true ∧
     inPassage «ulla» = true ∧
     inPassage «hezekiah» = true ∧
     (words.drop 14).take 2 = ["חד", "אמר"] ∧
     (words.drop 23).take 2 = ["וחד", "אמר"]) ∧
    (fits a b = true ↔ (a = true ∧ b = false) ∨ (a = false ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-eina» = true ∧
     inPassage «ulla» = true ∧
     inPassage «hezekiah» = true ∧
     (words.drop 44).take 8 = ["בשלמא", "למאן", "דאמר", "אילו", "מחשבותיו", "של", "אותו", "רשע"]) ∧
    (fits a b = true → fits b a = true ∧ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.FoundationsThreeReadings
