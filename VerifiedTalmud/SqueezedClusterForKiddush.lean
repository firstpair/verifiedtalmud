import VerifiedTalmud.Catalog
/-! 97b:1. The first flag marks juice squeezed from grapes, the second that it has fermented. Rava permits freshly squeezed juice, so fermentation is not required. The first flag marks that he squeezed the cluster, the second that he recites. He squeezes the juice and then recites the sanctification of the day over it. -/
namespace Talmud.SqueezedClusterForKiddush
open Catalog

def words : List String := ["דאמר", "רבא", "סוחט", "אדם", "אשכול", "של", "ענבים", "ואומר", "עליו", "קידוש", "היום"]

abbrev kiddushWine (grapeJuice fermented : Bool) : Bool := grapeJuice || fermented
abbrev squeezeThenRecite (squeezed recite : Bool) : Bool := squeezed && recite

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 5 = ["סוחט", "אדם", "אשכול", "של", "ענבים"]) ∧
    (kiddushWine true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 7).take 4 = ["ואומר", "עליו", "קידוש", "היום"]) ∧
    (squeezeThenRecite true r = r ∧ squeezeThenRecite false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SqueezedClusterForKiddush
