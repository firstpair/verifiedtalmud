import VerifiedTalmud.Catalog
/-! 9a:24–26. Yes; with no “hidden” stated, intentional and unwitting alike bring one offering. The five bring one offering for many acts. -/
namespace Talmud.OneOfferingForManyActs
open Catalog

def paragraph24 : List String := ["שבועת", "העדות:", "מנלן", "דת\"ר", "בכולן", "נאמר", "ונעלם", "כאן", "לא", "נאמר", "ונעלם", "לחייב", "על", "(השוגג", "כמזיד):"]
def paragraph25 : List String := ["שבועת", "הפקדון:", "מנלן", "יליף", "תחטא", "תחטא", "משבועת", "העדות:"]
def paragraph26 : List String := ["חמשה", "מביאין", "קרבן", "אחד", "על", "עבירות", "הרבה:", "קתני", "הבא", "על", "השפחה", "ביאות", "הרבה", "מנלן"]

def words : List String := paragraph24 ++ paragraph25 ++ paragraph26
abbrev offerings (acts : Nat) (oneForMany : Bool) : Nat := if oneForMany then 1 else acts

theorem textualCase  :
    ((words.drop 4).take 7 = ["בכולן", "נאמר", "ונעלם", "כאן", "לא", "נאמר", "ונעלם"]) ∧
    (offerings 1 true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 23).take 6 = ["חמשה", "מביאין", "קרבן", "אחד", "על", "עבירות"]) ∧
    (offerings n true = 1) := by
  refine ⟨by decide, ?_⟩
  simp [offerings]

end Talmud.OneOfferingForManyActs
