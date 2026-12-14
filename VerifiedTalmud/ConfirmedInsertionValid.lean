import VerifiedTalmud.Catalog
/-! 160b:18. Rabbi Yoḥanan requires that the insertion be confirmed at the end of the deed. The model treats a deed without an insertion as valid. The Gemara’s concern is that a forger would add text and then restore the closing formula. -/
namespace Talmud.ConfirmedInsertionValid
open Catalog

def words : List String := ["וליחוש", "דלמא", "מחיק", "ליה", "לשריר", "וקיים", "וכתב", "מאי", "דבעי", "והדר", "כתב", "שריר", "וקיים", "הא", "אמר", "ר'", "יוחנן", "תלויה", "מקויימת", "כשרה"]

abbrev valid (inserted confirmed : Bool) := !inserted || confirmed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 16).take 2 = ["יוחנן", "תלויה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 17).take 3 = ["תלויה", "מקויימת", "כשרה"]) ∧
    (valid true c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 6 = ["וליחוש", "דלמא", "מחיק", "ליה", "לשריר", "וקיים"]) ∧
    (valid false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ConfirmedInsertionValid
