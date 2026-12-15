import VerifiedTalmud.Catalog
/-! 2a:7. The first interpretation treats bira as the name of a particular place on the Temple Mount. The pair records the source and referent. His interpretation applies the designation to the entire Temple. -/
namespace Talmud.TwoScopesOfBira
open Catalog

def words : List String := ["מאי", "בירה", "אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "מקום", "היה", "בהר", "הבית", "ובירה", "שמו", "ור\"ל", "אמר", "כל", "המקדש", "כולו", "קרוי", "בירה", "שנאמר", "(דברי", "הימים", "א", "כט,", "יט)", "הבירה", "אשר", "הכינותי"]

inductive Scope where | namedPlace | wholeTemple deriving DecidableEq
abbrev reading (first : Bool) := if first then («rabbi-yochanan-b-napacha», Scope.namedPlace) else («rabbi-shimon-b-lakish», Scope.wholeTemple)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 3).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 15).take 1 = ["ור\"ל"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 2).take 7 = ["אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן"] ∧
     (words.drop 9).take 6 = ["מקום", "היה", "בהר", "הבית", "ובירה", "שמו"]) ∧
    (reading true = («rabbi-yochanan-b-napacha»,.namedPlace)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 17).take 5 = ["כל", "המקדש", "כולו", "קרוי", "בירה"]) ∧
    (reading false = («rabbi-shimon-b-lakish»,.wholeTemple) ∧ (reading false).2 ≠ (reading true).2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoScopesOfBira
