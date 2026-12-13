import VerifiedTalmud.Catalog
/-! 28b:10. The passage directs a priestly dedication to the priests. This is the only case that excludes upkeep in Rabbi Yehuda ben Beteira’s allocation rule. Rabbi Yehuda ben Beteira directs the unspecified dedication to Temple upkeep, giving it the same destination as an express dedication for upkeep. -/
namespace Talmud.UnspecifiedDedications
open Catalog

def words : List String := ["מתני׳", "חרמי", "כהנים", "אין", "להם", "פדיון", "אלא", "נותנים", "לכהנים", "כתרומה", "ר'", "יהודה", "בן", "בתירא", "אומר", "סתם", "חרמים", "לבדק", "הבית", "שנאמר", "(ויקרא", "כז,", "כח)", "כל", "חרם", "קדש", "קדשים", "הוא", "לה'"]

def repair (destination : Option Bool) := destination.getD true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-betera-(i)» then decide ((words.drop 11).take 3 = ["יהודה", "בן", "בתירא"]) else
  false

theorem textualCase (d : Option Bool) :
    (inPassage «rabbi-yehudah-b-betera-(i)» = true ∧
     (words.drop 1).take 9 = ["חרמי", "כהנים", "אין", "להם", "פדיון", "אלא", "נותנים", "לכהנים", "כתרומה"]) ∧
    (repair d = false ↔ d = some false) := by
  refine ⟨by decide, ?_⟩
  cases d with
  | none => decide
  | some b => cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-betera-(i)» = true ∧
     (words.drop 15).take 4 = ["סתם", "חרמים", "לבדק", "הבית"]) ∧
    (repair none = repair (some true) ∧ repair none ≠ repair (some false)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UnspecifiedDedications
