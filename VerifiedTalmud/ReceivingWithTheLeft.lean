import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 24a:16. The flag marks a handle fitted to the rim of the bowl. The preceding answer assumed that receiving with a finger is impossible. The earlier answer derived validity of the left hand from the impossibility of receiving with a finger. The model keeps only that dependence. -/
namespace Talmud.ReceivingWithTheLeft
open Catalog

def words : List String := ["אמר", "ליה", "רב", "סמא", "בריה", "דרב", "אשי", "לרבינא", "איפשר", "דעביד", "ליה", "אזן", "לשפת", "מזרק", "ומקבל", "בה"]

abbrev fingerPossible (handle : Bool) := handle
abbrev leftValid (fingerPossible : Bool) := !fingerPossible

def inPassage (p : Person) : Bool :=
  if p = «rav-sama-b-rav-ashi» then decide ((words.drop 3).take 4 = ["סמא", "בריה", "דרב", "אשי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-sama-b-rav-ashi» = true ∧
     (words.drop 8).take 6 = ["איפשר", "דעביד", "ליה", "אזן", "לשפת", "מזרק"]) ∧
    (fingerPossible h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-sama-b-rav-ashi» = true ∧
     (words.drop 14).take 2 = ["ומקבל", "בה"]) ∧
    (leftValid (fingerPossible h) = true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ReceivingWithTheLeft
