import VerifiedTalmud.Catalog
/-! 142a:6–7. The first flag marks Abaye’s refutation, the second a false rumor that the fetus died. For Rava the plunderers who acted on the rumor keep the property; for Abaye they do not. Abaye and Rava are named only in the English, so they are not people of this module. Age is in days and the flag marks a child already born. A child one day old inherits his mother’s property to pass it to his paternal brothers; a fetus does not. -/
namespace Talmud.RumoredDeathOfTheFetus
open Catalog

def paragraph6 : List String := ["מאי", "בינייהו", "איכא", "בינייהו", "ששמעו", "בו", "שמת", "ולא", "מת", "ואחר", "כך", "מת"]
def paragraph7 : List String := ["תא", "שמע", "תינוק", "בן", "יום", "אחד", "נוחל", "ומנחיל", "בן", "יום", "אחד", "אין", "עובר", "לא", "הא", "אמר", "רב", "ששת", "נוחל", "בנכסי", "האם", "להנחיל", "לאחין", "מן", "האב", "ודוקא", "בן", "יום", "אחד", "אבל", "עובר", "לא", "מאי", "טעמא"]

def words : List String := paragraph6 ++ paragraph7
abbrev inherits (ageDays : Nat) (born : Bool) : Bool := born && decide (1 ≤ ageDays)
abbrev plundererKeeps (abaye rumorOfDeath : Bool) : Bool := !abaye && rumorOfDeath

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 28).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 4).take 8 = ["ששמעו", "בו", "שמת", "ולא", "מת", "ואחר", "כך", "מת"]) ∧
    (plundererKeeps a true = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 30).take 7 = ["נוחל", "בנכסי", "האם", "להנחיל", "לאחין", "מן", "האב"]) ∧
    (inherits 1 true = true ∧ inherits 0 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RumoredDeathOfTheFetus
