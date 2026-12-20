import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 12b:23. Read Rav Asi’s words with their continuation on 13a. Contrast transfer at writing with a model in which the lien starts on borrowing. Assume the loan is eventually made. Count a purchase on or after the effective day as subject to the lien, resolving same-day order in advance. Hold all other requirements fixed. -/
namespace Talmud.AsiAcrossThePageOfTheDeed
open Catalog

def words : List String := ["אמר", "רב", "אסי"]
def context13ap1 : List String := ["בשטרי", "הקנאה", "דהא", "שעביד", "נפשיה"]


def lien (transfer : Bool) (writing borrowing : Nat) := if transfer then writing else borrowing

def inPassage (p : Person) : Bool :=
  if p = «rav-asi-deeds-of-transfer» then decide ((words.drop 0).take 3 = ["אמר", "רב", "אסי"]) else
  false

theorem transferAndLoan (w b : Nat) :
    (inPassage «rav-asi-deeds-of-transfer» = true ∧
     (context13ap1.drop 0).take 5 = ["בשטרי", "הקנאה", "דהא", "שעביד", "נפשיה"] ∧
     (words.drop 0).take 3 = ["אמר", "רב", "אסי"]) ∧
    (w ≤ b → lien false w b - lien true w b = b-w ∧ (lien true w b = lien false w b ↔ w = b)) := by
  refine ⟨by decide, ?_⟩
  simp [lien]

theorem buyerBetweenDates (w b p : Nat) :
    (inPassage «rav-asi-deeds-of-transfer» = true ∧
     (context13ap1.drop 0).take 5 = ["בשטרי", "הקנאה", "דהא", "שעביד", "נפשיה"] ∧
     (words.drop 0).take 3 = ["אמר", "רב", "אסי"]) ∧
    ((lien true w b ≤ p ∧ ¬lien false w b ≤ p) ↔ w ≤ p ∧ p < b) := by
  refine ⟨by decide, ?_⟩
  simp [lien]

end Talmud.AsiAcrossThePageOfTheDeed
