import VerifiedTalmud.Catalog
/-! 44a:10. The two liabilities in the Mishnah’s case. The comparison is restricted to Rav and Shmuel. -/
namespace Talmud.OxRansomDifference
open Catalog

def words : List String := ["גמ׳", "אמר", "שמואל", "פטור", "ממיתה", "וחייב", "בכופר", "ורב", "אמר", "פטור", "מזה", "ומזה"]

def named (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 2 = ["אמר", "שמואל"]) else
  if p = «rav» then decide ((words.drop 7).take 1 = ["ורב"]) else
  false
def liable (authority : Person) (ransom : Bool) := authority = «shmuel-(amora)» && ransom

theorem disagree (r : Bool) :
    named «shmuel-(amora)» = true ∧
    named «rav» = true ∧
    (words.drop 3).take 4 = ["פטור", "ממיתה", "וחייב", "בכופר"] ∧
    (words.drop 9).take 3 = ["פטור", "מזה", "ומזה"] ∧
    (liable «shmuel-(amora)» r ≠ liable «rav» r ↔ r = true) := by
  cases r <;> decide

theorem consensus (r : Bool) :
    named «shmuel-(amora)» = true ∧
    named «rav» = true ∧
    (words.drop 3).take 2 = ["פטור", "ממיתה"] ∧
    (words.drop 7).take 5 = ["ורב", "אמר", "פטור", "מזה", "ומזה"] ∧
    ((liable «shmuel-(amora)» r = false ∧ liable «rav» r = false) ↔ r = false) := by
  cases r <;> decide

end Talmud.OxRansomDifference
