import VerifiedTalmud.Catalog
/-! 84a:1–2. Count the identical introductions after the encounter. The addressee is not named in these lines. Two speech introductions precede the reference to the king and one precedes the final comparison of destinations after it. -/
namespace Talmud.ElijahDialogueTurns
open Catalog

def paragraph1 : List String := ["כי", "האי", "מעשה", "לידיה", "פגע", "ביה", "אליהו"]
def paragraph2 : List String := ["אמר", "ליה", "עד", "מתי", "אתה", "מוסר", "עמו", "של", "אלהינו", "להריגה", "אמר", "ליה", "מאי", "אעביד", "הרמנא", "דמלכא", "הוא", "אמר", "ליה", "אבוך", "ערק", "לאסיא", "את", "ערוק", "ללודקיא"]

def words : List String := paragraph1 ++ paragraph2
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 7).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «elijah» then decide ((words.drop 6).take 1 = ["אליהו"]) else
  false

theorem textualCase  :
    (inPassage «elijah» = true ∧
     (words.drop 4).take 3 = ["פגע", "ביה", "אליהו"] ∧
     (words.drop 7).take 4 = ["אמר", "ליה", "עד", "מתי"]) ∧
    (hits.length = 3 ∧ 6 < hits.headD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «elijah» = true ∧
     (words.drop 19).take 5 = ["מאי", "אעביד", "הרמנא", "דמלכא", "הוא"] ∧
     (words.drop 26).take 6 = ["אבוך", "ערק", "לאסיא", "את", "ערוק", "ללודקיא"]) ∧
    ((hits.filter (· < 22)).length = 2 ∧ hits.reverse.headD 0 < 28 ∧ 28 < 31) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ElijahDialogueTurns
