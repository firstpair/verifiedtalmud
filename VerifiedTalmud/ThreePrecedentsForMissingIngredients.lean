import VerifiedTalmud.Catalog
/-! 8a:17. Match Rav’s comparisons by oil and frankincense present. Assume the requisite flour is present. The full combination needs no omission precedent. None records only the absence of such a comparison. -/
namespace Talmud.ThreePrecedentsForMissingIngredients
open Catalog

def words : List String := ["גופא", "אמר", "רב", "מנחה", "קדושה", "בלא", "שמן", "(ואין", "דינה", "כעשרון", "חסר)", "שכן", "מצינו", "בלחם", "הפנים", "בלא", "לבונה", "שכן", "מצינו", "במנחת", "נסכים", "בלא", "שמן", "ובלא", "לבונה", "שכן", "מצינו", "במנחת", "חוטא"]

inductive Example where | showbread | libations | sinner deriving DecidableEq
abbrev precedent (oil incense : Bool) : Option Example := if oil then (if incense then none else some .libations) else (if incense then some .showbread else some .sinner)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 11).take 4 = ["שכן", "מצינו", "בלחם", "הפנים"] ∧
     (words.drop 15).take 6 = ["בלא", "לבונה", "שכן", "מצינו", "במנחת", "נסכים"]) ∧
    (precedent false true = some .showbread ∧ precedent true false = some .libations) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o f : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 21).take 8 = ["בלא", "שמן", "ובלא", "לבונה", "שכן", "מצינו", "במנחת", "חוטא"]) ∧
    (precedent o f = some .sinner ↔ o = false ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases f <;> decide

end Talmud.ThreePrecedentsForMissingIngredients
