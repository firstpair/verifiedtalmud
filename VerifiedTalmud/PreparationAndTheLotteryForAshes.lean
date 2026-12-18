import VerifiedTalmud.Catalog
/-! 28a:5. Compare a ready first arrival with a lottery loser. Abaye at 28a:6 distinguishes periods. Model the first inference without a tie. Under the later rule readiness admits a candidate to the lottery. Compare it with priority under the opening inference. -/
namespace Talmud.PreparationAndTheLotteryForAshes
open Catalog

def words : List String := ["מצאו", "נעול", "יודע", "וכו'", "מי", "שהוא", "רוצה", "לתרום", "את", "המזבח", "[וכו']:", "הא", "גופא", "קשיא", "אמרת", "מי", "שהוא", "רוצה", "לתרום", "את", "המזבח", "משכים", "וטובל", "עד", "שלא", "יבא", "הממונה", "אלמא", "לאו", "בפייס", "תליא", "מילתא", "והדר", "תני", "יבא", "ויפייס", "אלמא", "בפייס", "תליא", "מילתא"]

def context28ap6 : List String := ["אמר", "אביי", "לא", "קשיא", "כאן", "קודם", "תקנה", "כאן", "לאחר", "תקנה"]
abbrev selected1978 (ready first wins laterRule : Bool) := ready && (if laterRule then wins else first)
def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context28ap6.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase (r f : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 21).take 11 = ["משכים", "וטובל", "עד", "שלא", "יבא", "הממונה", "אלמא", "לאו", "בפייס", "תליא", "מילתא"]) ∧
    (selected1978 r f false false = true ↔ r = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases f <;> decide

theorem consequence (r f w : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 32).take 8 = ["והדר", "תני", "יבא", "ויפייס", "אלמא", "בפייס", "תליא", "מילתא"]) ∧
    (selected1978 r f w false ≠ selected1978 r f w true ↔ r = true ∧ f ≠ w) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases f <;> cases w <;> decide

end Talmud.PreparationAndTheLotteryForAshes
