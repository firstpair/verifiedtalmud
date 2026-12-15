import VerifiedTalmud.Catalog
/-! 81b:12. The first flag marks a man who knows his time, the second the net. Like fish, a man who does not know his time is caught suddenly. The first flag marks a hook, the second a wide net. Reish Lakish says the evil net is a hook, not a wide net. -/
namespace Talmud.EvilNetIsAHook
open Catalog

def words : List String := ["ואמר", "ריש", "לקיש", "מאי", "דכתיב", "(קהלת", "ט,", "יב)", "כי", "[גם]", "לא", "ידע", "האדם", "את", "עתו", "כדגים", "שנאחזים", "במצודה", "רעה", "מאי", "מצודה", "רעה", "אמר", "ר\"ל", "חכה:"]

abbrev snaredSuddenly (knowsTime net : Bool) : Bool := !knowsTime && net
abbrev isEvilNet (hook wideNet : Bool) : Bool := hook && !wideNet

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 15).take 4 = ["כדגים", "שנאחזים", "במצודה", "רעה"]) ∧
    (snaredSuddenly false n = n ∧ snaredSuddenly true n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 10).take 5 = ["לא", "ידע", "האדם", "את", "עתו"]) ∧
    (isEvilNet true false = true ∧ isEvilNet false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.EvilNetIsAHook
