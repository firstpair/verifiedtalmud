import VerifiedTalmud.Catalog
/-! 3:9:13. The derivation given so far establishes the rule only on one Tanna’s view; flags: Rebbi Aqiba’s view, another view. Rebbi Aqiba’s only, so a source for the other view is still needed. -/
namespace Talmud.SoFarRebbiAqiba
open Catalog

def words : List String := ["עַד", "כְּדוֹן", "כְרִבִּי", "עֲקִיבָה."]

abbrev covered (akivaView otherView : Bool) := akivaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 2).take 2 = ["כְרִבִּי", "עֲקִיבָה."]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 2 = ["עַד", "כְּדוֹן"]) ∧
    (covered true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 2).take 2 = ["כְרִבִּי", "עֲקִיבָה."]) ∧
    (covered false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.SoFarRebbiAqiba
