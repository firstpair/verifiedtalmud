import VerifiedTalmud.Catalog
/-! 16a:2–3. They call him a robber. The flag says whether the robber died. -/
namespace Talmud.DeadRobberDifference
open Catalog

def paragraph2 : List String := ["סוף", "סוף", "קרו", "ליה", "בני", "לוקח", "גזלנא"]
def paragraph3 : List String := ["אלא", "איכא", "בינייהו", "דמית", "גזלן", "מאן", "דאמר", "ניחא", "ליה", "לאיניש", "דלא", "לקריוהו", "גזלן", "הא", "מית", "ליה", "למ\"ד", "ניחא", "ליה", "דליקום", "בהמנותיה", "ה\"נ", "אע\"ג", "דמית", "ניחא", "ליה", "דליקום", "בהמנותיה"]

def words : List String := paragraph2 ++ paragraph3
abbrev matters3681 (robberDead : Bool) : Bool := robberDead

theorem textualCase  :
    ((words.drop 0).take 7 = ["סוף", "סוף", "קרו", "ליה", "בני", "לוקח", "גזלנא"]) ∧
    (matters3681 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 5 = ["אלא", "איכא", "בינייהו", "דמית", "גזלן"]) ∧
    (matters3681 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DeadRobberDifference
