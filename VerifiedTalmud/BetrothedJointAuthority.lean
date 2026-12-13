import VerifiedTalmud.Catalog
/-! 67a:5. Rabba’s reading for a betrothed young woman. Consider participation alone. -/
namespace Talmud.BetrothedJointAuthority
open Catalog

def words : List String := ["ונערה", "המאורסה", "אביה", "ובעלה", "מפירין", "נדריה", "מנלן", "אמר", "רבה", "אמר", "קרא", "(במדבר", "ל,", "ז)", "ואם", "היו", "תהיה", "לאיש", "ונדריה", "עליה", "מכאן", "לנערה", "המאורסה", "שאביה", "ובעלה", "מפירין", "נדריה", "אימא", "האי", "קרא", "בנשואה", "כתיב"]

def named (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 7).take 2 = ["אמר", "רבה"]) else
  false
def annul (father fiance : Bool) := father && fiance

theorem joint (a b : Bool) :
    named «rabbah-b-nachmani» = true ∧
    (words.drop 14).take 6 = ["ואם", "היו", "תהיה", "לאיש", "ונדריה", "עליה"] ∧
    (words.drop 23).take 4 = ["שאביה", "ובעלה", "מפירין", "נדריה"] ∧
    (annul a b = true ↔ a = true ∧ b = true) := by
  cases a <;> cases b <;> decide

theorem single (b : Bool) :
    named «rabbah-b-nachmani» = true ∧
    (words.drop 2).take 4 = ["אביה", "ובעלה", "מפירין", "נדריה"] ∧
    (annul false b = false ∧ annul b false = false) := by
  cases b <;> decide

end Talmud.BetrothedJointAuthority
