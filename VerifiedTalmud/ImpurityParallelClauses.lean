import VerifiedTalmud.Catalog
/-! 6b:16. Count the common five-word restriction in the comparison between punishment and an offering. Check the exact locations of both conclusions relative to the contrasting negative clauses. -/
namespace Talmud.ImpurityParallelClauses
open Catalog

def words : List String := ["ודין", "הוא", "הואיל", "והזהיר", "וענש", "על", "הטומאה", "וחייב", "קרבן", "על", "הטומאה", "מה", "כשהזהיר", "וענש", "על", "הטומאה", "לא", "הזהיר", "וענש", "אלא", "על", "טומאת", "מקדש", "וקדשיו", "אף", "כשחייב", "קרבן", "על", "הטומאה", "לא", "חייב", "אלא", "על", "טומאת", "מקדש", "וקדשיו"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 19).take 5).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


theorem textualCase  :
    ((words.drop 16).take 8 = ["לא", "הזהיר", "וענש", "אלא", "על", "טומאת", "מקדש", "וקדשיו"] ∧
     (words.drop 29).take 7 = ["לא", "חייב", "אלא", "על", "טומאת", "מקדש", "וקדשיו"]) ∧
    (hits.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 3 = ["מה", "כשהזהיר", "וענש"] ∧
     (words.drop 24).take 3 = ["אף", "כשחייב", "קרבן"]) ∧
    (hits = [16 + 3, 29 + 2]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImpurityParallelClauses
