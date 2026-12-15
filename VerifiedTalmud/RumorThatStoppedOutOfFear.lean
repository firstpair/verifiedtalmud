import VerifiedTalmud.Catalog
/-! 18b:21–22. The first flag marks that the rumor stopped during the day and a half, the second that it stopped out of fear of the person. A rumor that stopped of its own accord is baseless; one silenced by fear still stands. The first flag marks a rumor that did not stop, the second that the person has known enemies. If he has enemies, it is assumed that they spread the rumor, so it is disregarded. -/
namespace Talmud.RumorThatStoppedOutOfFear
open Catalog

def paragraph21 : List String := ["והני", "מילי", "דלא", "פסק", "ביני", "ביני", "אבל", "פסק", "ביני", "ביני", "לית", "לן", "בה", "וכי", "פסק", "ביני", "ביני", "לא", "אמרן", "אלא", "דלא", "פסק", "מחמת", "יראה", "אבל", "פסק", "מחמת", "יראה", "לא"]
def paragraph22 : List String := ["ולא", "אמרן", "אלא", "דלא", "הדר", "נבט", "אבל", "הדר", "נבט", "לא", "ולא", "אמרן", "אלא", "דלית", "ליה", "אויבים", "אבל", "אית", "ליה", "אויבים", "אויבים", "הוא", "דאפקוה", "לקלא:"]

def words : List String := paragraph21 ++ paragraph22
abbrev rumorStands (stopped byFear : Bool) : Bool := !stopped || byFear
abbrev rumorTaken (persistent hasEnemies : Bool) : Bool := persistent && !hasEnemies

theorem textualCase (f : Bool) :
    ((words.drop 24).take 5 = ["אבל", "פסק", "מחמת", "יראה", "לא"]) ∧
    (rumorStands true f = f ∧ rumorStands false f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (p : Bool) :
    ((words.drop 49).take 3 = ["אויבים", "הוא", "דאפקוה"]) ∧
    (rumorTaken p true = false ∧ rumorTaken p false = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.RumorThatStoppedOutOfFear
