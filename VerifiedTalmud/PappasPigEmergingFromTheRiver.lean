import VerifiedTalmud.Catalog
/-! 25a:12. Track only Pappa’s comparison with passing excrement. The second argument varies recent emergence. Model the supposition that the river removes the classification. The comparison concerns this source alone. -/
namespace Talmud.PappasPigEmergingFromTheRiver
open Catalog

def words : List String := ["א\"ר", "פפא", "פי", "חזיר", "כצואה", "עוברת", "דמי", "פשיטא", "לא", "צריכא", "אע\"ג", "דסליק", "מנהרא"]

abbrev passing (pigMouth _emerged : Bool) := pigMouth
abbrev proposed (pigMouth emerged : Bool) := pigMouth && !emerged

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 1 = ["פפא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 2).take 5 = ["פי", "חזיר", "כצואה", "עוברת", "דמי"]) ∧
    (passing true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (p r : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 8).take 5 = ["לא", "צריכא", "אע\"ג", "דסליק", "מנהרא"]) ∧
    (passing p r ≠ proposed p r ↔ p = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases r <;> decide

end Talmud.PappasPigEmergingFromTheRiver
