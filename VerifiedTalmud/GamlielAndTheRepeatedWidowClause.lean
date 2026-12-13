import VerifiedTalmud.Catalog
/-! 10a:7. The whole eight-word clause on a widow’s settlement occurs twice, once before and once after the renewed attribution. The five intervening words consist precisely of the attribution and the verb introducing it. Both statements have the same ending. -/
namespace Talmud.GamlielAndTheRepeatedWidowClause
open Catalog

def words : List String := ["ואי", "בעית", "אימא", "כולה", "רבן", "שמעון", "בן", "גמליאל", "היא", "וחסורי", "מיחסרא", "והכי", "קתני", "מכאן", "סמכו", "חכמים", "לכתובת", "אשה", "מן", "התורה", "כתובת", "אלמנה", "אינה", "מדברי", "תורה", "אלא", "מדברי", "סופרים", "שרבן", "שמעון", "בן", "גמליאל", "אומר", "כתובת", "אלמנה", "אינה", "מדברי", "תורה", "אלא", "מדברי", "סופרים"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 20).take 8).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 4).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 9).take 2 = ["וחסורי", "מיחסרא"] ∧
     (words.drop 13).take 3 = ["מכאן", "סמכו", "חכמים"] ∧
     (words.drop 20).take 5 = ["כתובת", "אלמנה", "אינה", "מדברי", "תורה"]) ∧
    (hits.length = 2 ∧ hits.headD 0 + 8 = 28 ∧ hits.getLast?.getD 0 + 8 = words.length) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 28).take 5 = ["שרבן", "שמעון", "בן", "גמליאל", "אומר"] ∧
     (words.drop 25).take 3 = ["אלא", "מדברי", "סופרים"]) ∧
    (hits.headD 0 + 13 = hits.getLast?.getD 0 ∧ (words.drop (hits.headD 0 + 8)).take 5 = (words.drop 28).take 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GamlielAndTheRepeatedWidowClause
