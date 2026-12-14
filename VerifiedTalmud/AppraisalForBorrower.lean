import VerifiedTalmud.Catalog
/-! 11a:9–10. A thief and a robber are excluded. The third flag selects the first reading of Shmuel’s remark about a borrower. “Abba” is taken to be Rav. For a borrower who did not otherwise cause damage the outcomes differ exactly when the readings do. -/
namespace Talmud.AppraisalForBorrower
open Catalog

def paragraph9 : List String := ["אמר", "שמואל", "אין", "שמין", "לא", "לגנב", "ולא", "לגזלן", "אלא", "לנזקין", "ואני", "אומר", "אף", "לשואל", "ואבא", "מודה", "לי"]
def paragraph10 : List String := ["איבעיא", "להו", "ה\"ק", "אף", "לשואל", "שמין", "ואבא", "מודה", "לי", "או", "דלמא", "ה\"ק", "ואני", "אומר", "אף", "לשואל", "אין", "שמין", "ואבא", "מודה", "לי"]

def words : List String := paragraph9 ++ paragraph10
abbrev assessed (damager borrower firstReading : Bool) := damager || (borrower && firstReading)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 2 = ["אמר", "שמואל"]) else
  if p = «rav» then decide ((words.drop 14).take 3 = ["ואבא", "מודה", "לי"]) else
  false

theorem textualCase (b r : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 2).take 8 = ["אין", "שמין", "לא", "לגנב", "ולא", "לגזלן", "אלא", "לנזקין"]) ∧
    (assessed false b r = true ↔ b = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases r <;> decide

theorem consequence (a b : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 20).take 3 = ["אף", "לשואל", "שמין"] ∧
     (words.drop 31).take 4 = ["אף", "לשואל", "אין", "שמין"]) ∧
    (assessed false true a ≠ assessed false true b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AppraisalForBorrower
