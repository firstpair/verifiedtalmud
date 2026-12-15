import VerifiedTalmud.Catalog
/-! 51a:12–13. Count the other three separately in the proposed inference. The next paragraph challenges the collective formulation. Model the objection as invalidating the whole collective act if at least one recipient cannot acquire. -/
namespace Talmud.FiveWomenAndAnIndivisibleDeclaration
open Catalog

def paragraph12 : List String := ["אמר", "לך", "רבא", "ולטעמיך", "אימא", "סיפא", "מעשה", "בחמש", "נשים", "ובהן", "שתי", "אחיות", "וליקט", "אחד", "כלכלה", "של", "תאנים", "ושלהן", "היתה", "ושל", "שביעית", "היתה", "ואמר", "הרי", "כולכם", "מקודשות", "לי", "בכלכלה", "זו", "ואמרו", "חכמים", "אין", "אחיות", "מקודשות", "אחיות", "הוא", "דאינן", "מקודשות", "הא", "נכריות", "מקודשות"]
def paragraph13 : List String := ["ה\"ד", "אילימא", "דאמר", "כולכם", "קני", "את", "וחמור", "הוא", "ואת", "וחמור", "לא", "קנה"]

def words : List String := paragraph12 ++ paragraph13
abbrev effective (joint : Bool) (total excluded : Nat) := if joint && decide (0 < excluded) then 0 else total - excluded

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "לך", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 6).take 6 = ["מעשה", "בחמש", "נשים", "ובהן", "שתי", "אחיות"] ∧
     (words.drop 38).take 3 = ["הא", "נכריות", "מקודשות"]) ∧
    (effective false 5 2 = 3 ∧ effective true 5 2 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n k : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 42).take 3 = ["אילימא", "דאמר", "כולכם"] ∧
     (words.drop 49).take 4 = ["ואת", "וחמור", "לא", "קנה"]) ∧
    ((effective true n k < effective false n k) ↔ 0 < k ∧ k < n) := by
  refine ⟨by decide, ?_⟩
  by_cases h : 0 < k <;> simp [effective,h] <;> omega

end Talmud.FiveWomenAndAnIndivisibleDeclaration
