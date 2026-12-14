import VerifiedTalmud.Catalog
/-! 14a:11. The number counts adornments, the flag the grace itself. They sang of a bride with no eye shadow, no rouge and no dye who still has grace: grace without any adornment. Ordain for us men like these, not sophists; ordination is sought for one who is like them and free of sophistry. -/
namespace Talmud.SongsForTheOrdainedSages
open Catalog

def words : List String := ["כי", "סמכוה", "לר'", "זירא", "שרו", "ליה", "הכי", "לא", "כחל", "ולא", "שרק", "ולא", "פירכוס", "ויעלת", "חן", "כי", "סמכוה", "לרבי", "אמי", "ולרבי", "אסי", "שרו", "להו", "הכי", "כל", "מן", "דין", "כל", "מן", "דין", "סמוכו", "לנא", "לא", "תסמכו", "לנא", "לא", "מסרמיטין", "ולא", "מסרמיסין", "ואמרי", "לה", "לא", "מחמיסין", "ולא", "מטורמיסין"]

abbrev graceful (adornments : Nat) (grace : Bool) : Bool := grace && adornments == 0
abbrev ordainFor (likeThese avoidsSophistry : Bool) : Bool := likeThese && avoidsSophistry

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 3).take 1 = ["זירא"]) else
  if p = «rabbi-ammi» then decide ((words.drop 18).take 1 = ["אמי"]) else
  if p = «rabbi-assi» then decide ((words.drop 20).take 1 = ["אסי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 7).take 6 = ["לא", "כחל", "ולא", "שרק", "ולא", "פירכוס"]) ∧
    (graceful 0 g = g ∧ graceful 1 g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 24).take 8 = ["כל", "מן", "דין", "כל", "מן", "דין", "סמוכו", "לנא"]) ∧
    (ordainFor true a = a ∧ ordainFor false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.SongsForTheOrdainedSages
