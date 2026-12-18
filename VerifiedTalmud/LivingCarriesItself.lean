import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 66b:4–5. The flags mark a living being and a sick one. A healthy living animal carries itself, so the carrier is exempt; a sick one does not, so the case differs. The flags mark a ban on carrying out on Yom Kippur and Yom Kippur falling on Shabbat. A separate derivation for Shabbat is needed only if Yom Kippur has no such ban. -/
namespace Talmud.LivingCarriesItself
open Catalog

def paragraph4 : List String := ["כמאן", "דלא", "כרבי", "נתן", "דאי", "רבי", "נתן", "האמר", "חי", "נושא", "את", "עצמו", "אפילו", "תימא", "רבי", "נתן", "חלה", "שאני"]
def paragraph5 : List String := ["אמר", "רפרם", "זאת", "אומרת", "עירוב", "והוצאה", "לשבת", "ואין", "עירוב", "והוצאה", "ליום", "הכפורים"]

def words : List String := paragraph4 ++ paragraph5
abbrev carrierLiable (living sick : Bool) : Bool := !living || sick
abbrev extraVerseNeeded (carryingBannedOnYomKippur onShabbat : Bool) : Bool := !carryingBannedOnYomKippur && onShabbat

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 4).take 3 = ["דאי", "רבי", "נתן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rafram-unspecified» then decide ((paragraph5.drop 1).take 1 = ["רפרם"]) else
  false

theorem textualCase (s : Bool) :
    (participant «rafram-unspecified» = true) ∧
    ((inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 7).take 5 = ["האמר", "חי", "נושא", "את", "עצמו"] ∧
     (words.drop 16).take 2 = ["חלה", "שאני"]) ∧
    (carrierLiable true s = s ∧ carrierLiable false s = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (c : Bool) :
    (participant «rafram-unspecified» = true) ∧
    ((inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 20).take 10 = ["זאת", "אומרת", "עירוב", "והוצאה", "לשבת", "ואין", "עירוב", "והוצאה", "ליום", "הכפורים"]) ∧
    (extraVerseNeeded c true = true ↔ c = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.LivingCarriesItself
