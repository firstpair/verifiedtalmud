import VerifiedTalmud.Catalog
/-! 27a:8–9. Let e and s be the times of eating and of separating the portion. The ruling allows the first to come earlier. The flags record impurity that issues from the body and the act of eating as opposed to touching. -/
namespace Talmud.DiasporaTerumaLimits
open Catalog

def paragraph8 : List String := ["ואמר", "שמואל", "תרומת", "חוצה", "לארץ", "אוכל", "והולך", "ואח\"כ", "מפריש"]
def paragraph9 : List String := ["ואמר", "שמואל", "אין", "תרומת", "חוצה", "לארץ", "אסורה", "אלא", "במי", "שהטומאה", "יוצאה", "עליו", "מגופו", "והני", "מילי", "באכילה", "אבל", "בנגיעה", "לית", "לן", "בה"]

def words : List String := paragraph8 ++ paragraph9
abbrev forbidden (bodily eating : Bool) := bodily && eating

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 1 = ["שמואל"]) else
  false

theorem textualCase (e s : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 5 = ["תרומת", "חוצה", "לארץ", "אוכל", "והולך"]) ∧
    (e < s → e ≠ s ∧ ¬ s < e) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (b e : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 16).take 6 = ["אלא", "במי", "שהטומאה", "יוצאה", "עליו", "מגופו"] ∧
     (words.drop 24).take 3 = ["באכילה", "אבל", "בנגיעה"]) ∧
    (forbidden b e = true ↔ b = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases e <;> decide

end Talmud.DiasporaTerumaLimits
