import VerifiedTalmud.Catalog
/-! 19a:15. The first flag marks food that must be brought from river to river, the second forty days without rain between rainfalls. For Rav the forty-day gap is a plague that leads to drought, so they cry out. Rav Naḥman calls it drought when produce must be carried by river from one place to another; the model counts that case as drought as well. -/
namespace Talmud.PlagueOfDroughtFromRiverToRiver
open Catalog

def words : List String := ["וכן", "שפסקו", "גשמים", "בין", "גשם", "לגשם", "כו':", "מאי", "מכת", "בצורת", "אמר", "רב", "יהודה", "אמר", "רב", "מכה", "המביאה", "לידי", "בצורת", "אמר", "רב", "נחמן", "נהרא", "אנהרא"]

abbrev drought (importedRiverToRiver rainlessForty : Bool) : Bool := importedRiverToRiver || rainlessForty

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 11).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 14).take 2 = ["רב", "מכה"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 20).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 15).take 4 = ["מכה", "המביאה", "לידי", "בצורת"]) ∧
    (drought false true = true ∧ drought false false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 22).take 2 = ["נהרא", "אנהרא"]) ∧
    (drought true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.PlagueOfDroughtFromRiverToRiver
