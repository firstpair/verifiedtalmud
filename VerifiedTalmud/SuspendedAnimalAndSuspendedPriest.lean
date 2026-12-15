import VerifiedTalmud.Catalog
/-! 26a:19–20. The flags mark that the blood was over the inner court, over the north, and that the offering is of the most sacred order. If the air of the court counts as the court for offerings of lesser sanctity, the air of the north should count as the north for the most sacred. The flags mark an offering of the most sacred order, an animal suspended and then slaughtered, and a suspended priest who collected the blood. All cases are fit except a suspended animal slaughtered as a most sacred offering, and a suspended priest who collected in either kind. -/
namespace Talmud.SuspendedAnimalAndSuspendedPriest
open Catalog

def paragraph19 : List String := ["אמר", "רבא", "מאי", "שנא", "תלה", "וקיבל", "בקדשים", "קלים", "דכשרה", "דאויר", "פנים", "כפנים", "דמי", "בקדשי", "קדשים", "נמי", "אויר", "צפון", "כצפון", "דמי"]
def paragraph20 : List String := ["אלא", "אמר", "רבא", "בין", "בקדשי", "קדשים", "בין", "בקדשים", "קלים", "כשרות", "בר", "מן", "תלה", "ושחט", "בקדשי", "קדשים", "נתלה", "וקיבל", "בין", "בקדשי", "קדשים", "בין", "בקדשים", "קלים"]

def words : List String := paragraph19 ++ paragraph20
abbrev collectedInPlace (overInside overNorth mostSacred : Bool) : Bool := if mostSacred then overNorth else overInside
abbrev fitSuspended (mostSacred animalHungSlaughtered priestHungCollected : Bool) : Bool := !(mostSacred && animalHungSlaughtered) && !priestHungCollected

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (i n : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 13).take 7 = ["בקדשי", "קדשים", "נמי", "אויר", "צפון", "כצפון", "דמי"]) ∧
    (collectedInPlace i n true = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases n <;> decide

theorem consequence (m a p : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 30).take 6 = ["בר", "מן", "תלה", "ושחט", "בקדשי", "קדשים"]) ∧
    (fitSuspended m a p = true ↔ (m = false ∨ a = false) ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases a <;> cases p <;> decide

end Talmud.SuspendedAnimalAndSuspendedPriest
