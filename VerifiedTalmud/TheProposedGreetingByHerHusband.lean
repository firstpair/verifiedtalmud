import VerifiedTalmud.Catalog
/-! 70b:1. Distinguish the proposed husband route from another intermediary within this reported exchange. Compare the stated generalization with a hypothetical rule limited to another messenger. -/
namespace Talmud.TheProposedGreetingByHerHusband
open Catalog

def words : List String := ["אין", "שואלין", "בשלום", "אשה", "על", "ידי", "בעלה", "אמר", "ליה", "הכי", "אמר", "שמואל", "אין", "שואלין", "בשלום", "אשה", "כלל", "שלחה", "ליה", "דביתהו", "שרי", "ליה", "תגריה", "דלא", "נישוויך", "כשאר", "עם", "הארץ"]

inductive Route where | direct | husband | messenger deriving DecidableEq
abbrev blocked (general : Bool) (r : Route) := general = true ∨ r = .messenger

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 10).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 4).take 3 = ["על", "ידי", "בעלה"] ∧
     (words.drop 12).take 5 = ["אין", "שואלין", "בשלום", "אשה", "כלל"]) ∧
    (¬ blocked false .husband ∧ blocked true .husband) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Route) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 12).take 5 = ["אין", "שואלין", "בשלום", "אשה", "כלל"]) ∧
    ((blocked true r ∧ ¬ blocked false r) ↔ (r = .husband ∨ r = .direct)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TheProposedGreetingByHerHusband
