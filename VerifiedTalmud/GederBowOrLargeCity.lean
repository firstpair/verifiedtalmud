import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 61a:17–19. The flags mark Geder being shaped like a bow and its two ends lying less than four thousand cubits apart, so that its limit is measured from the imaginary bowstring. Explanation 1 is the bow-shaped city; explanation 2 is that Geder was a large city and Ḥamtan a small one. In Rav Tavyomi’s version the two answers are left unassigned (“one said … and one said”). Rav Kahana is not linked because the name has several bearers. -/
namespace Talmud.GederBowOrLargeCity
open Catalog

def paragraph17 : List String := ["רב", "ספרא", "אמר", "עיר", "העשויה", "כקשת", "הואי"]
def paragraph18 : List String := ["רב", "דימי", "בר", "חיננא", "אמר", "אנשי", "עיר", "גדולה", "ואנשי", "עיר", "קטנה", "הואי"]
def paragraph19 : List String := ["רב", "כהנא", "מתני", "הכי", "רב", "טביומי", "מתני", "הכי", "רב", "ספרא", "ורב", "דימי", "בר", "חיננא", "חד", "אמר", "עיר", "העשויה", "כקשת", "הואי", "וחד", "אמר", "אנשי", "עיר", "קטנה", "ואנשי", "עיר", "גדולה", "הואי:"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev withinBowLimit (bowShaped gapUnderFourThousand : Bool) := bowShaped && gapUnderFourThousand
abbrev explanation (p : Person) : Nat := if p = «rav-safra» then 1 else if p = «rav-dimi-b-hinnana» then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-safra» then decide ((words.drop 0).take 3 = ["רב", "ספרא", "אמר"]) else
  if p = «rav-dimi-b-hinnana» then decide ((words.drop 7).take 5 = ["רב", "דימי", "בר", "חיננא", "אמר"]) else
  if p = «rebbi-tavyome» then decide ((words.drop 23).take 3 = ["רב", "טביומי", "מתני"]) else
  false

theorem textualCase (b g : Bool) :
    (inPassage «rav-safra» = true ∧
     inPassage «rav-dimi-b-hinnana» = true ∧
     inPassage «rebbi-tavyome» = true ∧
     (words.drop 3).take 4 = ["עיר", "העשויה", "כקשת", "הואי"]) ∧
    (withinBowLimit b g = true ↔ b = true ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases g <;> decide

theorem consequence  :
    (inPassage «rav-safra» = true ∧
     inPassage «rav-dimi-b-hinnana» = true ∧
     inPassage «rebbi-tavyome» = true ∧
     (words.drop 33).take 8 = ["חד", "אמר", "עיר", "העשויה", "כקשת", "הואי", "וחד", "אמר"]) ∧
    (explanation «rav-safra» = 1 ∧ explanation «rav-dimi-b-hinnana» = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GederBowOrLargeCity
