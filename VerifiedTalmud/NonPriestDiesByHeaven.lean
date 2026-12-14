import VerifiedTalmud.Catalog
/-! 84a:13. The first flag marks a non-priest who performed the service, the second that the verbal analogy between the two “approaching” verses applies; there death is by Heaven, so here too. Without it the verse alone would not fix the manner of death. -/
namespace Talmud.NonPriestDiesByHeaven
open Catalog

def words : List String := ["זר", "ששימש", "במקדש:", "תניא", "רבי", "ישמעאל", "אומר", "נאמר", "כאן", "(במדבר", "יח,", "ז)", "והזר", "הקרב", "יומת", "ונאמר", "להלן", "(במדבר", "יז,", "כח)", "כל", "הקרב", "הקרב", "אל", "משכן", "ה'", "ימות", "מה", "להלן", "בידי", "שמים", "אף", "כאן", "בידי", "שמים"]

abbrev deathByHeaven (nonPriestServed analogyApplies : Bool) : Bool := nonPriestServed && analogyApplies

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 5).take 1 = ["ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 27).take 8 = ["מה", "להלן", "בידי", "שמים", "אף", "כאן", "בידי", "שמים"]) ∧
    (deathByHeaven true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n a : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 12).take 3 = ["והזר", "הקרב", "יומת"]) ∧
    (deathByHeaven n a = true ↔ (n = true ∧ a = true)) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases a <;> decide

end Talmud.NonPriestDiesByHeaven
