import VerifiedTalmud.Catalog
/-! 29a:16. A true flag marks a bird burnt offering, a false flag an ordinary bird. A rule of one sign would fail for the burnt offering. -/
namespace Talmud.BirdOfferingTwoSigns
open Catalog

def words : List String := ["רב", "שימי", "בר", "אשי", "אמר", "רישא", "בחולין", "מהכא", "דקתני", "אחד", "בעוף", "ואי", "ס\"ד", "בקדשים", "הא", "איכא", "עולת", "העוף", "דבעי", "שני", "סימנים"]

abbrev signsNeeded (burnt : Bool) : Nat := if burnt then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rav-shimi-b-ashi» then decide ((words.drop 1).take 1 = ["שימי"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-shimi-b-ashi» = true ∧
     (words.drop 8).take 3 = ["דקתני", "אחד", "בעוף"]) ∧
    (signsNeeded o = 1 ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-shimi-b-ashi» = true ∧
     (words.drop 14).take 7 = ["הא", "איכא", "עולת", "העוף", "דבעי", "שני", "סימנים"]) ∧
    (signsNeeded o = 2 ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.BirdOfferingTwoSigns
