import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 5b:11. Rav Ḥanin bar Rava is 1 and Rav is 2. The paragraph breaks off at the page end; the ruling itself is on the next page and is not modeled here. -/
namespace Talmud.BreachedAlleyTradition
open Catalog

def words : List String := ["אמר", "רב", "חנין", "בר", "רבא", "אמר", "רב", "מבוי", "שנפרץ"]

abbrev topic (alley breached : Bool) := alley && breached
abbrev source (speaker : Nat) : Nat := speaker + 1

def inPassage (p : Person) : Bool :=
  if p = «rav-hanin-b-rava» then decide ((words.drop 2).take 3 = ["חנין", "בר", "רבא"]) else
  if p = «rav» then decide ((words.drop 4).take 3 = ["רבא", "אמר", "רב"]) else
  false

theorem textualCase  :
    (inPassage «rav-hanin-b-rava» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 7 = ["אמר", "רב", "חנין", "בר", "רבא", "אמר", "רב"]) ∧
    (source 1 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rav-hanin-b-rava» = true ∧
     inPassage «rav» = true ∧
     (words.drop 7).take 2 = ["מבוי", "שנפרץ"]) ∧
    (topic a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.BreachedAlleyTradition
