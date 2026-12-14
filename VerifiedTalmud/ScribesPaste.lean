import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 42b:16–17. Code the anonymous local explanation, cobblers’ paste, as one and the named explanation as two. He explains it as a cosmetic of wealthy girls. -/
namespace Talmud.ScribesPaste
open Catalog

def paragraph16 : List String := ["וקולן", "של", "סופרים", "וכו':", "הכא", "תרגומא", "פרורא", "דאושכפי"]
def paragraph17 : List String := ["רב", "שימי", "מחוזנאה", "אמר", "זה", "טיפולן", "של", "בנות", "עשירים", "שמשיירות", "אותו", "לבנות", "עניים"]

def words : List String := paragraph16 ++ paragraph17
abbrev reading (p : Option Person) : Nat := if p = some «rav-shimi-of-mehoza» then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rav-shimi-of-mehoza» then decide ((words.drop 9).take 2 = ["שימי", "מחוזנאה"]) else
  false

theorem textualCase  :
    (inPassage «rav-shimi-of-mehoza» = true ∧
     (words.drop 4).take 4 = ["הכא", "תרגומא", "פרורא", "דאושכפי"]) ∧
    (reading none = 1 ∧ reading (some «rav-shimi-of-mehoza») = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-shimi-of-mehoza» = true ∧
     (words.drop 12).take 9 = ["זה", "טיפולן", "של", "בנות", "עשירים", "שמשיירות", "אותו", "לבנות", "עניים"]) ∧
    (reading (some «rav-shimi-of-mehoza») ≠ reading none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScribesPaste
