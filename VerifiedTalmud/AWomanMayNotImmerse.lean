import VerifiedTalmud.Catalog
/-! 66b:11. Rav Shmuel bar Rav Yitzḥak states it; the conditions follow in the next paragraph, outside this passage. The catalog’s rabbi-shmuel-b-yitzhak is written רב שמואל בר יצחק. The flag says the case is the one Rav Shmuel bar Rav Yitzḥak restricts; then she may not immerse. -/
namespace Talmud.AWomanMayNotImmerse
open Catalog

def words : List String := ["אמר", "רב", "שמואל", "בר", "רב", "יצחק", "אשה", "לא", "תטבול"]

abbrev mayImmerse (p : Person) (restricted : Bool) : Bool := !(decide (p = «rabbi-shmuel-b-yitzhak») && restricted)
abbrev forbids (speaker : Person) (woman : Bool) : Bool := decide (speaker = «rabbi-shmuel-b-yitzhak») && woman

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 1).take 5 = ["רב", "שמואל", "בר", "רב", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 0).take 6 = ["אמר", "רב", "שמואל", "בר", "רב", "יצחק"]) ∧
    (forbids «rabbi-shmuel-b-yitzhak» true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 6).take 3 = ["אשה", "לא", "תטבול"]) ∧
    (mayImmerse «rabbi-shmuel-b-yitzhak» b = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.AWomanMayNotImmerse
