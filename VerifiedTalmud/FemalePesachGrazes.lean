import VerifiedTalmud.Catalog
/-! 97b:8. Set aside. Grazes. -/
namespace Talmud.FemalePesachGrazes
open Catalog

def words : List String := ["מתני׳", "המפריש", "נקבה", "לפסחו", "או", "זכר", "בן", "שתי", "שנים", "ירעה", "עד", "שיסתאב", "וימכר", "ויפלו", "דמיו", "לנדבה", "לשלמים"]

abbrev graze5689 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 3 = ["המפריש", "נקבה", "לפסחו"]) ∧
    (graze5689 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 3 = ["ירעה", "עד", "שיסתאב"]) ∧
    (graze5689 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FemalePesachGrazes
