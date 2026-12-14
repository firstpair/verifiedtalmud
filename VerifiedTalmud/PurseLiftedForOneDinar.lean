import VerifiedTalmud.Catalog
/-! 44a:6. Count the coins in the purse. The flag marks a coin that is guarded as well outside the purse; the question is left unresolved. -/
namespace Talmud.PurseLiftedForOneDinar
open Catalog

def words : List String := ["בעי", "רב", "אשי", "הגביה", "ארנקי", "ליטול", "הימנה", "דינר", "מהו", "חמרא", "הוא", "דלא", "מינטר", "אלא", "אגב", "חמרא", "אבל", "זוזא", "מינטר", "או", "דלמא", "שאני", "נטירותא", "דארנקי", "מנטירותא", "דדינר", "תיקו:"]

abbrev liableForAll (coinGuardedAlone : Bool) := !coinGuardedAlone

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["בעי", "רב", "אשי"]) else
  false

theorem textualCase (purse rest : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 3).take 6 = ["הגביה", "ארנקי", "ליטול", "הימנה", "דינר", "מהו"]) ∧
    (purse = rest + 1 → 1 ≤ purse) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (g : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 21).take 5 = ["שאני", "נטירותא", "דארנקי", "מנטירותא", "דדינר"]) ∧
    (liableForAll g = true ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.PurseLiftedForOneDinar
