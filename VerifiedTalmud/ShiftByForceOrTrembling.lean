import VerifiedTalmud.Catalog
/-! 35a:6–7. Moved by his force it is impure; moved only by trembling it stays pure. All agree on the rule; they disagree about trembling caused by his force, which one Tanna counts as a shift and the other does not. -/
namespace Talmud.ShiftByForceOrTrembling
open Catalog

def paragraph6 : List String := ["אמר", "אביי", "ותיסברא", "והתניא", "אהל", "וניסט", "טמא", "כלי", "ואינו", "ניסט", "טהור", "וקתני", "סיפא", "ואם", "היו", "ניסוטין", "טמאים", "זה", "הכלל", "ניסט", "מחמת", "כחו", "טמא", "מחמת", "רעדה", "טהור"]
def paragraph7 : List String := ["אלא", "אמר", "אביי", "דכ\"ע", "היסט", "מחמת", "כחו", "טמא", "מחמת", "רעדה", "טהור", "והכא", "ברעדה", "מחמת", "כחו", "עסקינן", "ובהא", "קא", "מיפלגי", "דמר", "סבר", "הוי", "היסט", "ומר", "סבר", "לא", "הוי", "היסט"]

def words : List String := paragraph6 ++ paragraph7
abbrev impureByShift (shifted byForce : Bool) := shifted && byForce
abbrev countsAsShift (tremblingFromForce viewCounts : Bool) := tremblingFromForce && viewCounts

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 19).take 7 = ["ניסט", "מחמת", "כחו", "טמא", "מחמת", "רעדה", "טהור"]) ∧
    (impureByShift true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (v : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 37).take 5 = ["והכא", "ברעדה", "מחמת", "כחו", "עסקינן"]) ∧
    (countsAsShift true v = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.ShiftByForceOrTrembling
