import VerifiedTalmud.Catalog
/-! 88b:12. Rav Yehuda reports that Shmuel rejects the comparison. Model recovery by a retained right common to both cases or by an additional rule for the husband alone. Different outcomes force the additional rule and exclude the common ground. In this model changing the special rule leaves the outcome unchanged precisely when the shared right already suffices. This is a limit on inference from outcomes, not a claim about which rule Shmuel applied. -/
namespace Talmud.ShmuelAndTheLimitsOfTheTransferAnalogy
open Catalog

def words : List String := ["אהדרוה", "לקמיה", "דרב", "יהודה", "אמר", "להו", "הכי", "אמר", "שמואל", "זו", "אינה", "דומה", "למשנתנו"]

def recovers (retained special : Bool) := retained || special

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 2 = ["דרב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 8).take 1 = ["שמואל"]) else
  false

theorem textualCase (common extra : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 6).take 3 = ["הכי", "אמר", "שמואל"] ∧
     (words.drop 9).take 4 = ["זו", "אינה", "דומה", "למשנתנו"]) ∧
    (recovers common extra ≠ recovers common false ↔ common = false ∧ extra = true) := by
  refine ⟨by decide, ?_⟩
  cases common <;> cases extra <;> decide

theorem consequence (common : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 4 = ["אהדרוה", "לקמיה", "דרב", "יהודה"] ∧
     (words.drop 9).take 4 = ["זו", "אינה", "דומה", "למשנתנו"]) ∧
    (recovers common true = recovers common false ↔ common = true) := by
  refine ⟨by decide, ?_⟩
  cases common <;> decide

end Talmud.ShmuelAndTheLimitsOfTheTransferAnalogy
