import VerifiedTalmud.Catalog
/-! 64a:6–7. The flag marks a corpse. A creeping animal defiles until evening and a corpse for seven days; the dilemma asks whether the difference separates them. Both defile until evening, but a carcass defiles in the measure of an olive and a creeping animal in the measure of a lentil. -/
namespace Talmud.CorpseAboveACreepingAnimal
open Catalog

def paragraph6 : List String := ["את\"ל", "בתר", "כלי", "אזלינן", "מת", "על", "גבי", "שרץ", "מהו", "כיון", "דהאי", "טומאת", "ערב", "והאי", "טומאת", "שבעה", "כמאן", "דמחתא", "טומאה", "בכלי", "דמיא", "או", "דילמא", "טומאה", "סמיכתא", "היא"]
def paragraph7 : List String := ["ואת\"ל", "כמאן", "דמחתא", "טומאה", "בכלי", "דמיא", "וטמא", "ודאי", "שרץ", "על", "גבי", "נבלה", "ונבלה", "צפה", "מהו", "כיון", "דתרוייהו", "טומאת", "ערב", "אינון", "טומאה", "סמיכתא", "היא", "או", "דילמא", "האי", "כזית", "והאי", "כעדשה"]

def words : List String := paragraph6 ++ paragraph7
abbrev impurityDays (corpse : Bool) : Nat := if corpse then 7 else 1
abbrev minimumSize (creeping : Bool) : String := if creeping then "lentil" else "olive"

theorem textualCase  :
    ((words.drop 9).take 7 = ["כיון", "דהאי", "טומאת", "ערב", "והאי", "טומאת", "שבעה"]) ∧
    (impurityDays true = 7 ∧ impurityDays false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 51).take 4 = ["האי", "כזית", "והאי", "כעדשה"]) ∧
    (minimumSize true = "lentil" ∧ minimumSize false = "olive") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CorpseAboveACreepingAnimal
