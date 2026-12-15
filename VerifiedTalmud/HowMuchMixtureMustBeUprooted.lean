import VerifiedTalmud.Catalog
/-! 6a:16. Rav Shmuel bar Yitzḥak answers by the measure of a mishna; quantities are counted in that measure per seah (the measure itself is given in the next paragraph), threshold 1. The one taught for every seah that contains the admixture: the test is per seah, so twice the measure is still over the threshold. -/
namespace Talmud.HowMuchMixtureMustBeUprooted
open Catalog

def words : List String := ["ועד", "כמה", "אמר", "רב", "שמואל", "בר", "יצחק", "כאותה", "ששנינו", "כל", "סאה", "שיש", "בה"]

abbrev mustUproot (perSeah threshold : Nat) : Bool := decide (perSeah ≥ threshold)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 3).take 4 = ["רב", "שמואל", "בר", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 0).take 7 = ["ועד", "כמה", "אמר", "רב", "שמואל", "בר", "יצחק"]) ∧
    (mustUproot 1 1 = true ∧ mustUproot 0 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 7).take 6 = ["כאותה", "ששנינו", "כל", "סאה", "שיש", "בה"]) ∧
    (mustUproot 2 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HowMuchMixtureMustBeUprooted
