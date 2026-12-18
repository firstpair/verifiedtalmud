import VerifiedTalmud.Catalog
/-! 58a:4. The objection to Shmuel grants the same master-made seal in both cases. Holding other risks fixed leaves no distinction. Permit the neck case without another risk. The proposed difference requires a separate obstacle on clothing, whose nature is left open here. -/
namespace Talmud.TheObjectionFromTheSealOnClothing
open Catalog

def words : List String := ["במאי", "אוקימתא", "להא", "דשמואל", "דעבד", "ליה", "רביה", "בחותם", "שבכסותו", "אמאי", "לא"]

abbrev allowed1376 (master extraRisk : Bool) := master && !extraRisk

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 1 = ["דשמואל"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 7 = ["במאי", "אוקימתא", "להא", "דשמואל", "דעבד", "ליה", "רביה"]) ∧
    (allowed1376 true r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 7).take 4 = ["בחותם", "שבכסותו", "אמאי", "לא"]) ∧
    ((allowed1376 true false = true ∧ allowed1376 true c = false) ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheObjectionFromTheSealOnClothing
