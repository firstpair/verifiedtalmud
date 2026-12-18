import VerifiedTalmud.Catalog
/-! 25a:16. Read the introduction with Bava Metzia 25b:1–2. Model only the reported arrangement requiring announcement. Count the two supporting positions and the coin above them. Hold the number three fixed. The second arrangement lacks the top coin. This test leaves other grounds for announcement open. -/
namespace Talmud.TheQuestionOfTheThreeArrangedCoins
open Catalog

def words : List String := ["בעי", "רב", "אשי"]

abbrev announce1353 (left right top : Nat) := left = 1 ∧ right = 1 ∧ top = 1

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (l r t : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 3 = ["בעי", "רב", "אשי"]) ∧
    (announce1353 l r t → l + r + t = 3) := by
  refine ⟨by decide, ?_⟩
  unfold announce1353
  omega

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 1).take 2 = ["רב", "אשי"]) ∧
    (announce1353 1 1 1 ∧ 2 + 1 + 0 = 3 ∧ ¬ announce1353 2 1 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheQuestionOfTheThreeArrangedCoins
