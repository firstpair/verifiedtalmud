import VerifiedTalmud.Catalog
/-! 57b:5–6. The flags mark that the slave is an adult and that he knows the nature of idol worship, the baraita’s own definition of an adult. Slaves are like the sons of maidservants: only adults render the wine libation wine. The flags mark that we follow Rav and that the gentile is an adult. Rav says even a one-day-old baby renders wine libation wine; the baraita teaches that a minor does not, so for a baby the wine is forbidden only under Rav. -/
namespace Talmud.DayOldBabyAndLibationWine
open Catalog

def paragraph5 : List String := ["הא", "קמ\"ל", "עבדים", "דומיא", "דבני", "שפחות", "מה", "בני", "שפחות", "גדולים", "הוא", "דעושין", "יין", "נסך", "קטנים", "אין", "עושין", "יין", "נסך", "אף", "עבדים", "נמי", "גדולים", "עושין", "יין", "נסך", "קטנים", "אין", "עושין", "יין", "נסך"]
def paragraph6 : List String := ["לאפוקי", "מדרב", "דאמר", "רב", "תינוק", "בן", "יומו", "עושה", "יין", "נסך", "קמ\"ל", "דלא"]

def words : List String := paragraph5 ++ paragraph6
abbrev makesLibation (adult knowsIdolatry : Bool) : Bool := adult && knowsIdolatry
abbrev ravRule (ravView adult : Bool) : Bool := ravView || adult

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 33).take 2 = ["דאמר", "רב"]) else
  false

theorem textualCase (a k : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 22).take 9 = ["גדולים", "עושין", "יין", "נסך", "קטנים", "אין", "עושין", "יין", "נסך"]) ∧
    (makesLibation a k = false ↔ a = false ∨ k = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases k <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 35).take 6 = ["תינוק", "בן", "יומו", "עושה", "יין", "נסך"]) ∧
    (ravRule r false = r ∧ ravRule r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.DayOldBabyAndLibationWine
