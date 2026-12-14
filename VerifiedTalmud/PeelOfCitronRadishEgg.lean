import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 108b:8. Count the citron, the radish and the egg. The flag records the outer peel or shell. The teaching is cited with the title Rabbi, and the planner pairs it with Rav Yehuda bar Ḥaviva. -/
namespace Talmud.PeelOfCitronRadishEgg
open Catalog

def words : List String := ["תני", "ר'", "יהודה", "בר", "חביבא", "אתרוג", "צנון", "וביצה", "אילמלא", "קליפתן", "החיצונה", "אינן", "יוצאין", "מבני", "מעיים", "לעולם"]

abbrev passes (hasOuterPeel : Bool) := hasOuterPeel

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-haviva» then decide ((words.drop 2).take 3 = ["יהודה", "בר", "חביבא"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rav-yehudah-b-haviva» = true ∧
     (words.drop 5).take 3 = ["אתרוג", "צנון", "וביצה"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (h : Bool) :
    (inPassage «rav-yehudah-b-haviva» = true ∧
     (words.drop 8).take 8 = ["אילמלא", "קליפתן", "החיצונה", "אינן", "יוצאין", "מבני", "מעיים", "לעולם"]) ∧
    (passes h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.PeelOfCitronRadishEgg
