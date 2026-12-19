import VerifiedTalmud.Catalog
/-! 20b:19. Rabba treats use without actual knowledge in the sacred case like known use of ordinary property. The comparison is completed at 21a:1. With knowledge fixed the distinction matters exactly when actual knowledge is absent. This leaves the general rent question open. -/
namespace Talmud.SacredPropertyImputedNotice
open Catalog

def words : List String := ["כדרבה", "דאמר", "רבה", "הקדש", "שלא", "מדעת"]

def context21ap1 : List String := ["כהדיוט", "מדעת", "דמי"]
def treatedAsKnown (sacred actualKnowledge : Bool) :=
  sacred || actualKnowledge

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 2 = ["דאמר", "רבה"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 3).take 3 = ["הקדש", "שלא", "מדעת"]) ∧
    ((context21ap1.drop 0).take 3 = ["כהדיוט", "מדעת", "דמי"] ∧ (treatedAsKnown true false = treatedAsKnown false true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (knew : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 3 = ["כדרבה", "דאמר", "רבה"]) ∧
    ((context21ap1.drop 0).take 3 = ["כהדיוט", "מדעת", "דמי"] ∧ (treatedAsKnown true knew ≠ treatedAsKnown false knew ↔ knew = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases knew <;> decide

end Talmud.SacredPropertyImputedNotice
