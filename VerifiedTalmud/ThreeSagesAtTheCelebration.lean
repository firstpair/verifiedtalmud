import VerifiedTalmud.Catalog
/-! 80a:15. The first flag marks Rav and the second that the other sage is Shmuel. Rav Asi, Rav’s colleague, is the first of that name in the catalog. Rav, Shmuel and Rav Asi; the occasion is given in two versions, a son’s first week or his redemption. -/
namespace Talmud.ThreeSagesAtTheCelebration
open Catalog

def words : List String := ["רב", "ושמואל", "ורב", "אסי", "איקלעו", "לבי", "שבוע", "הבן", "ואמרי", "לה", "לבי", "ישוע", "הבן", "רב", "לא", "עייל", "קמיה", "דשמואל"]

abbrev precedes (isRav otherIsShmuel : Bool) := !(isRav && otherIsShmuel)
abbrev guests (first second third : Nat) : Nat := first + second + third

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["רב", "ושמואל", "ורב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 3 = ["ושמואל", "ורב", "אסי"]) else
  if p = «rav-assi» then decide ((words.drop 2).take 3 = ["ורב", "אסי", "איקלעו"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 13).take 5 = ["רב", "לא", "עייל", "קמיה", "דשמואל"]) ∧
    (precedes true s = !s ∧ precedes false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a b c : Nat) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 0).take 5 = ["רב", "ושמואל", "ורב", "אסי", "איקלעו"]) ∧
    (a = 1 → b = 1 → c = 1 → guests a b c = 3) := by
  refine ⟨by decide, ?_⟩
  unfold guests
  omega

end Talmud.ThreeSagesAtTheCelebration
