import VerifiedTalmud.Catalog
/-! 104b:4–5. Fowl and cheese on one table are cold with cold, which does not prohibit; Abaye answers that the prohibition is a decree lest one put them in a boiling pot. The flags mark cold with cold and that decree. A secondary vessel does not cook, so the decree is lest he put them in the first pot that was on the fire; the flags mark a first vessel and heat. -/
namespace Talmud.ColdInColdAndTheBoilingPot
open Catalog

def paragraph4 : List String := ["מתקיף", "לה", "רב", "ששת", "סוף", "סוף", "צונן", "בצונן", "הוא", "אמר", "אביי", "גזירה", "שמא", "יעלה", "באילפס", "רותח"]
def paragraph5 : List String := ["סוף", "סוף", "כלי", "שני", "הוא", "וכלי", "שני", "אינו", "מבשל", "אלא", "גזירה", "שמא", "יעלה", "באילפס", "ראשון:"]

def words : List String := paragraph4 ++ paragraph5
abbrev forbidden (coldInCold decreeForHotPot : Bool) : Bool := !coldInCold || decreeForHotPot
abbrev cooks (firstVessel hot : Bool) : Bool := firstVessel && hot

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 2).take 2 = ["רב", "ששת"]) else
  if p = «abaye» then decide ((words.drop 9).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 4).take 5 = ["סוף", "סוף", "צונן", "בצונן", "הוא"]) ∧
    (forbidden c true = true ∧ forbidden true false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 21).take 4 = ["וכלי", "שני", "אינו", "מבשל"]) ∧
    (cooks false h = false ∧ cooks true true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ColdInColdAndTheBoilingPot
