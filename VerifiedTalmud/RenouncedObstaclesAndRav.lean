import VerifiedTalmud.Catalog
/-! 28b:4. The first flag marks an owner who renounced the object, the second damage to vessels. Only then does the exemption of Pit apply. If he did not renounce it, it is still his property and he is not exempt for the vessels. -/
namespace Talmud.RenouncedObstaclesAndRav
open Catalog

def words : List String := ["ורב", "הני", "מילי", "היכא", "דאפקרינהו", "אבל", "היכא", "דלא", "אפקרינהו", "ממונו", "הוא"]

abbrev exemptAsPit (renounced damagedVessels : Bool) : Bool := renounced && damagedVessels

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 1 = ["ורב"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 0).take 5 = ["ורב", "הני", "מילי", "היכא", "דאפקרינהו"]) ∧
    (exemptAsPit true v = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 5).take 6 = ["אבל", "היכא", "דלא", "אפקרינהו", "ממונו", "הוא"]) ∧
    (exemptAsPit false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.RenouncedObstaclesAndRav
