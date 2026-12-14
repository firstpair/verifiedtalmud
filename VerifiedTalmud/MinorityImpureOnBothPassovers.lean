import VerifiedTalmud.Catalog
/-! 80a:15–17. The flag records whether the public brought the first Passover. Nobody brings the first Passover, so the flag is false. -/
namespace Talmud.MinorityImpureOnBothPassovers
open Catalog

def paragraph15 : List String := ["איתמר", "היו", "רובן", "זבין", "ומיעוטן", "טמאי", "מתים", "אמר", "רב", "אותן", "טמאי", "מתים", "אינן", "עושין", "לא", "בראשון", "ולא", "בשני"]
def paragraph16 : List String := ["ראשון", "לא", "עבדי", "דהוו", "מיעוטא", "ומיעוטא", "לא", "עבדי", "בראשון", "בשני", "נמי", "לא", "עבדי", "כל", "היכא", "דעבדי", "ציבור", "בראשון", "עביד", "יחיד", "בשני", "כל", "היכא", "דלא", "עבדי", "ציבור", "בראשון", "לא", "עביד", "יחיד", "בשני"]
def paragraph17 : List String := ["אמר", "להו", "שמואל", "זילו", "אמרו", "ליה", "לאבא", "(במדבר", "ט,", "ב)", "ויעשו", "בני", "ישראל", "את", "הפסח", "במועדו", "מאי", "עבדת", "ליה", "אמר", "להו", "זילו", "אמרו", "ליה", "כי", "הוו", "כולהו", "זבין", "מאי", "עבדת", "ליה", "אלא", "כיון", "דלא", "אפשר", "לא", "אפשר", "הכא", "נמי", "לא", "אפשר"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev individualOnSecond (publicOnFirst : Bool) := publicOnFirst

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 7).take 3 = ["אמר", "רב", "אותן"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 51).take 1 = ["שמואל"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 31).take 8 = ["כל", "היכא", "דעבדי", "ציבור", "בראשון", "עביד", "יחיד", "בשני"]) ∧
    (individualOnSecond p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 73).take 7 = ["כי", "הוו", "כולהו", "זבין", "מאי", "עבדת", "ליה"]) ∧
    (individualOnSecond false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MinorityImpureOnBothPassovers
