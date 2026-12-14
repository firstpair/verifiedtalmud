import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 13a:15–16. It collects from neither sold nor free property. The lender can still use the paper to stop his flask. -/
namespace Talmud.NoteWithoutLien
open Catalog

def paragraph15 : List String := ["שמואל", "לטעמיה", "דאמר", "שמואל", "אומר", "היה", "רבי", "מאיר", "שטר", "חוב", "שאין", "בו", "אחריות", "נכסים", "אין", "גובה", "לא", "ממשעבדי", "ולא", "מבני", "חרי"]
def paragraph16 : List String := ["וכי", "מאחר", "שאינו", "גובה", "אמאי", "יחזיר", "אמר", "רבי", "נתן", "בר", "אושעיא", "לצור", "על", "פי", "צלוחיתו", "של", "מלוה"]

def words : List String := paragraph15 ++ paragraph16
abbrev collects (hasLien fromSoldProperty : Bool) := hasLien
abbrev useful (collectable asStopper : Bool) := collectable || asStopper

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 2 = ["שמואל", "לטעמיה"]) else
  if p = «rabbi-meir» then decide ((words.drop 6).take 2 = ["רבי", "מאיר"]) else
  if p = «rav-natan-b-oshaya» then decide ((words.drop 29).take 3 = ["נתן", "בר", "אושעיא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rav-natan-b-oshaya» = true ∧
     (words.drop 14).take 7 = ["אין", "גובה", "לא", "ממשעבדי", "ולא", "מבני", "חרי"]) ∧
    (collects false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rav-natan-b-oshaya» = true ∧
     (words.drop 32).take 6 = ["לצור", "על", "פי", "צלוחיתו", "של", "מלוה"]) ∧
    (useful false a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.NoteWithoutLien
