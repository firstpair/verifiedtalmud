import VerifiedTalmud.Catalog
/-! 27a:17. The flags record that a rule forbids the act and that the sage did it. The Gemara goes on to limit the rule cited in Rav’s name. -/
namespace Talmud.YirmeyaPrayerObjection
open Catalog

def words : List String := ["ורבי", "ירמיה", "היכי", "עביד", "הכי", "והא", "אמר", "רב", "יהודה", "אמר", "רב", "לעולם", "אל", "יתפלל", "אדם"]

abbrev objection (ruleForbids acted : Bool) := ruleForbids && acted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 1).take 1 = ["ירמיה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 7).take 4 = ["רב", "יהודה", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 6).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (r a : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 2).take 3 = ["היכי", "עביד", "הכי"]) ∧
    (objection r a = true ↔ r = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 11).take 4 = ["לעולם", "אל", "יתפלל", "אדם"]) ∧
    (objection false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.YirmeyaPrayerObjection
