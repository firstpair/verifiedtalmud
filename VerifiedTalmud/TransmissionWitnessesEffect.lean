import VerifiedTalmud.Catalog
/-! 94b:1. The first flag marks a deed transmitted before witnesses and the second the view of Rabbi Elazar. Shmuel follows Rabbi Elazar. Rabbi Elazar, the Tanna of this rule, is left unnamed, since the catalog has several of that name. The witnesses to the transmission effect it; without them the deed does not take effect on his view. -/
namespace Talmud.TransmissionWitnessesEffect
open Catalog

def words : List String := ["ושמואל", "דאמר", "כרבי", "אלעזר", "דאמר", "עדי", "מסירה", "כרתי"]

abbrev deedEffective (transmissionWitnessed elazarView : Bool) := transmissionWitnessed && elazarView

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 2 = ["ושמואל", "דאמר"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 4 = ["ושמואל", "דאמר", "כרבי", "אלעזר"]) ∧
    (deedEffective t true = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (e : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 3 = ["עדי", "מסירה", "כרתי"]) ∧
    (deedEffective false e = false ∧ deedEffective true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TransmissionWitnessesEffect
