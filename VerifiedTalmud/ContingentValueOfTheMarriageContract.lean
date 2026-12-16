import VerifiedTalmud.Catalog
/-! 3a:8–9. Treat the face amount as fixed. Both widowhood and divorce trigger collection. The valuation question concerns the present price of this contingent claim. If the wife dies first the purchaser receives nothing. The contrast explains why appraisal is needed without assuming probabilities or a discount rate. -/
namespace Talmud.ContingentValueOfTheMarriageContract
open Catalog

def paragraph8 : List String := ["מתני׳", "מעידין", "אנו", "את", "איש", "פלוני", "שגירש", "את", "אשתו", "ולא", "נתן", "לה", "כתובתה", "והלא", "בין", "היום", "ובין", "למחר", "סופו", "ליתן", "לה", "כתובתה"]
def paragraph9 : List String := ["אומדין", "כמה", "אדם", "רוצה", "ליתן", "בכתובתה", "של", "זו", "שאם", "נתאלמנה", "או", "נתגרשה", "ואם", "מתה", "יירשנה", "בעלה:"]

def words : List String := paragraph8 ++ paragraph9
inductive Event176 where | widowed | divorced | diesFirst deriving DecidableEq
abbrev payout176 (face : Nat) (e : Event176) := match e with
  | .widowed | .divorced => face
  | .diesFirst => 0

theorem textualCase (f : Nat) :
    ((words.drop 13).take 9 = ["והלא", "בין", "היום", "ובין", "למחר", "סופו", "ליתן", "לה", "כתובתה"] ∧
     (words.drop 30).take 4 = ["שאם", "נתאלמנה", "או", "נתגרשה"]) ∧
    (payout176 f .widowed = f ∧ payout176 f .divorced = f) := by
  refine ⟨by decide, ?_⟩
  exact ⟨rfl,rfl⟩

theorem consequence (f : Nat) :
    ((words.drop 22).take 8 = ["אומדין", "כמה", "אדם", "רוצה", "ליתן", "בכתובתה", "של", "זו"] ∧
     (words.drop 34).take 4 = ["ואם", "מתה", "יירשנה", "בעלה:"]) ∧
    (payout176 f .diesFirst < payout176 f .widowed ↔ 0 < f) := by
  refine ⟨by decide, ?_⟩
  rfl

end Talmud.ContingentValueOfTheMarriageContract
