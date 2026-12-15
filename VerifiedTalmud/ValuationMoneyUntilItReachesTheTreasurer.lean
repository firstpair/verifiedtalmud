import VerifiedTalmud.Catalog
/-! 139b:1–2. The statement (Rav Hamnuna, left unnamed as an identical-entry case) says everyone agrees: flags: he said “upon me”, the money reached the treasurer. The money is non-sacred in his hand until it reaches the Temple treasurer. -/
namespace Talmud.ValuationMoneyUntilItReachesTheTreasurer
open Catalog

def paragraph1 : List String := ["יכול", "אף", "זה", "כן", "ת\"ל", "ונתן", "את", "הערכך", "וגו'", "חולין", "עד", "שיבאו", "לידי", "גזבר"]
def paragraph2 : List String := ["אלא", "אי", "איתמר", "הכי", "איתמר", "אמר", "רב", "המנונא", "הכל", "מודים", "בערכין", "דאע\"ג", "דלא", "אמר", "עלי", "מיחייב", "דכתיב", "(ויקרא", "כז,", "כג)", "ונתן", "את", "הערכך", "חולין", "הן", "בידך", "עד", "שיבאו", "לידי", "גזבר:"]

def words : List String := paragraph1 ++ paragraph2
abbrev ownerLiable (saidUponMe reachedTreasurer : Bool) : Bool := !reachedTreasurer

theorem textualCase (a b : Bool) :
    ((words.drop 22).take 8 = ["הכל", "מודים", "בערכין", "דאע\"ג", "דלא", "אמר", "עלי", "מיחייב"]) ∧
    (ownerLiable a b = !b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a : Bool) :
    ((words.drop 9).take 5 = ["חולין", "עד", "שיבאו", "לידי", "גזבר"]) ∧
    (ownerLiable a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ValuationMoneyUntilItReachesTheTreasurer
