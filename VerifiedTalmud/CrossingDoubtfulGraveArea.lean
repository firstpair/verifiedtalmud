import VerifiedTalmud.Catalog
/-! 30b:15. The flags record blowing the ground while walking and a field already trodden. The second statement is reported by Rabbi Yehuda bar Ami, who has no catalog entry, in Rav Yehuda’s name. -/
namespace Talmud.CrossingDoubtfulGraveArea
open Catalog

def words : List String := ["ולכהן", "בבית", "הפרס:", "דאמר", "רב", "יהודה", "אמר", "שמואל", "מנפח", "אדם", "בית", "הפרס", "והולך", "רבי", "יהודה", "בר", "אמי", "משמיה", "דרב", "יהודה", "אמר", "בית", "הפרס", "שנידש", "טהור:"]

abbrev passable (blown trodden : Bool) := blown || trodden

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 3).take 3 = ["דאמר", "רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 7).take 1 = ["שמואל"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 5 = ["מנפח", "אדם", "בית", "הפרס", "והולך"]) ∧
    (passable true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (b t : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 21).take 4 = ["בית", "הפרס", "שנידש", "טהור:"]) ∧
    (passable b t = false ↔ b = false ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases t <;> decide

end Talmud.CrossingDoubtfulGraveArea
