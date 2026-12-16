import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 120b:1. In the second report of Rava on 120a, Rabbi Eliezer ben Mahavai treats a mole as exceptional. The first tanna does not. Test reliance on the mark alone when the ordinary route is unavailable. If ordinary marks suffice for the standard being tested, the distinction no longer affects reliance. This isolates the disagreement under the stricter standard. -/
namespace Talmud.TheMoleAsAnExceptionalMark
open Catalog

def words : List String := ["סימן", "מובהק", "קא", "מיפלגי", "מר", "סבר", "סימן", "מובהק", "ומר", "סבר", "לאו", "סימן", "מובהק"]

abbrev rely956 (exceptional ordinaryAccepted : Bool) := exceptional || ordinaryAccepted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-mahavai» then decide ((words.drop 4).take 4 = ["מר", "סבר", "סימן", "מובהק"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-eliezer-b-mahavai» = true ∧
     (words.drop 0).take 4 = ["סימן", "מובהק", "קא", "מיפלגי"] ∧
     (words.drop 4).take 4 = ["מר", "סבר", "סימן", "מובהק"]) ∧
    (rely956 e false = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-eliezer-b-mahavai» = true ∧
     (words.drop 8).take 5 = ["ומר", "סבר", "לאו", "סימן", "מובהק"]) ∧
    (rely956 true a = rely956 false a ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheMoleAsAnExceptionalMark
