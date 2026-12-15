import VerifiedTalmud.Catalog
/-! 12a:13. The first flag marks a field the last gleaners have passed through, the second a poor collector. Abaye says the Sages treated the field as one the last gleaners have passed, where anyone may collect. The first flag marks the son walking behind his father, the second that the poor see him. The poor give up on the field themselves, thinking the son will collect it. -/
namespace Talmud.LastGleanersAndTheSharecroppersSon
open Catalog

def words : List String := ["אלא", "אמר", "אביי", "עשאוה", "כמי", "שהלכו", "בה", "נמושות", "דעניים", "גופייהו", "מסחי", "דעתייהו", "סברי", "בריה", "דהיאך", "מלקטי", "ליה"]

abbrev freeToCollect (gleanersPassed isPoor : Bool) : Bool := isPoor || gleanersPassed
abbrev poorWithdraw (sonBehind poorSee : Bool) : Bool := sonBehind && poorSee

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 3).take 5 = ["עשאוה", "כמי", "שהלכו", "בה", "נמושות"]) ∧
    (freeToCollect true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 8).take 4 = ["דעניים", "גופייהו", "מסחי", "דעתייהו"]) ∧
    (poorWithdraw true s = s ∧ poorWithdraw false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LastGleanersAndTheSharecroppersSon
