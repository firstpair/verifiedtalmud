import VerifiedTalmud.Catalog
/-! 74a:16. Paragraph twelve names Rabbi Shimon ben Yehuda citing Rabbi Shimon. The clarification on 74b counts the incoming fruit among the three. Two others are the minimum strict majority against one. Hold fixed the first transfer from the large mixture to two others. The ruling concerns the further transfer to another place. The intermediate mixture alone does not establish that premise. -/
namespace Talmud.TheThreePomegranatesInTheSecondMixture
open Catalog

def words : List String := ["אמר", "מר", "מריבוא", "לשלשה", "ומשלשה", "למקום", "אחר", "מותר"]

abbrev majority980 (others : Nat) := 1 < others
abbrev transferred980 (others : Nat) (again : Bool) := majority980 others ∧ again = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-yehudah» then decide ((words.drop 0).take 2 = ["אמר", "מר"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 2).take 2 = ["מריבוא", "לשלשה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-shimon-b-yehudah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 4 = ["אמר", "מר", "מריבוא", "לשלשה"]) ∧
    (n + 1 = 3 → majority980 n ∧ ¬ majority980 (n - 1)) := by
  refine ⟨by decide, ?_⟩
  unfold majority980
  omega

theorem consequence (a : Bool) :
    (inPassage «rabbi-shimon-b-yehudah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 4).take 4 = ["ומשלשה", "למקום", "אחר", "מותר"]) ∧
    (transferred980 2 a ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheThreePomegranatesInTheSecondMixture
