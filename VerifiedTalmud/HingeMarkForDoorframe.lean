import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 11b:10–11. Rav Avya explains the mark as a socket for a hinge. They answered that he had said nothing. -/
namespace Talmud.HingeMarkForDoorframe
open Catalog

def paragraph10 : List String := ["אמר", "ריש", "לקיש", "משום", "ר'", "ינאי", "צורת", "הפתח", "צריכה", "היכר", "ציר", "מאי", "היכר", "ציר", "אמר", "רב", "אויא", "אבקתא"]
def paragraph11 : List String := ["אשכחינהו", "רב", "אחא", "בריה", "דרב", "אויא", "לתלמידי", "דרב", "אשי", "אמר", "להו", "אמר", "מר", "מידי", "בצורת", "הפתח", "אמרו", "ליה", "לא", "אמר", "ולא", "כלום"]

def words : List String := paragraph10 ++ paragraph11
abbrev valid (hingeMark : Bool) := hingeMark
abbrev reported : List String := []

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 2 = ["ריש", "לקיש"]) else
  if p = «rabbi-yannai» then decide ((words.drop 5).take 1 = ["ינאי"]) else
  if p = «rav-avya» then decide ((words.drop 15).take 2 = ["רב", "אויא"]) else
  if p = «rav-aha-b-rav-avya» then decide ((words.drop 20).take 4 = ["אחא", "בריה", "דרב", "אויא"]) else
  if p = «rav-ashi» then decide ((words.drop 26).take 1 = ["אשי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rav-avya» = true ∧
     inPassage «rav-aha-b-rav-avya» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 6).take 5 = ["צורת", "הפתח", "צריכה", "היכר", "ציר"]) ∧
    (valid h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rav-avya» = true ∧
     inPassage «rav-aha-b-rav-avya» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 36).take 4 = ["לא", "אמר", "ולא", "כלום"]) ∧
    (reported.length = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HingeMarkForDoorframe
