import VerifiedTalmud.Catalog
/-! 111a:9. Restrict the comparison to the two organs in the passage and to the particular preparation requirement discussed. Identify the dish by its stated ingredient. No broader inference about diet is made. -/
namespace Talmud.TheSpleenDishPreparedForShmuel
open Catalog

def words : List String := ["וה\"מ", "כבדא", "אבל", "טחלא", "שומנא", "בעלמא", "הוא", "כי", "הא", "דשמואל", "עבדי", "ליה", "תבשילא", "דטחלי", "ביומא", "דעביד", "מלתא"]

inductive Organ where | liver | spleen deriving DecidableEq
abbrev subjectToRule (o : Organ) := o = .liver
abbrev dish := Organ.spleen

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 9).take 1 = ["דשמואל"]) else
  false

theorem textualCase (o : Organ) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 7 = ["וה\"מ", "כבדא", "אבל", "טחלא", "שומנא", "בעלמא", "הוא"]) ∧
    (¬ subjectToRule o ↔ o = .spleen) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 7).take 7 = ["כי", "הא", "דשמואל", "עבדי", "ליה", "תבשילא", "דטחלי"]) ∧
    (dish ≠ .liver ∧ ¬ subjectToRule dish) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheSpleenDishPreparedForShmuel
