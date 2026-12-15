import VerifiedTalmud.Catalog
/-! 80a:8. Shmuel (the Amora) holds like Rabbi (Yehuda HaNasi). The flags mark that the animal was lost at the time of setting aside and that a replacement was set aside. Such an animal is left to die. -/
namespace Talmud.ShmuelHoldsLikeRabbi
open Catalog

def words : List String := ["שמואל", "כרבי", "סבירא", "ליה", "דאמר", "אבודה", "בשעת", "הפרשה", "מתה"]

abbrev dies (lostAtSeparation replacementSet : Bool) : Bool := lostAtSeparation && replacementSet
abbrev holder : Person := «shmuel-(amora)»
abbrev followed : Person := «rabi»

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 1 = ["שמואל"]) else
  if p = «rabi» then decide ((words.drop 1).take 1 = ["כרבי"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 0).take 4 = ["שמואל", "כרבי", "סבירא", "ליה"]) ∧
    (holder = «shmuel-(amora)» ∧ followed = «rabi») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 4).take 5 = ["דאמר", "אבודה", "בשעת", "הפרשה", "מתה"]) ∧
    (dies true r = r ∧ dies false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ShmuelHoldsLikeRabbi
