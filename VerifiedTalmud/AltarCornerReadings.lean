import VerifiedTalmud.Catalog
/-! 58b:8–9. TEXTUAL RECONSTRUCTION Extract the four pairs of directions for each teacher in order. Normalize only the order within a pair. -/
namespace Talmud.AltarCornerReadings
open Catalog

def text : List String := ["מזרחית", "דרומית", "דרומית", "מערבית", "מערבית", "צפונית", "צפונית", "מזרחית", "דברי", "רבי", "עקיבא", "רבי", "יוסי", "הגלילי", "אומר", "מקרן", "מזרחית", "צפונית", "צפונית", "מערבית", "מערבית", "דרומית", "דרומית", "מזרחית"]

inductive Corner where | se | sw | nw | ne deriving DecidableEq
def decode (a b : String) : Option Corner :=
  if (a,b) = ("מזרחית","דרומית") ∨ (a,b) = ("דרומית","מזרחית") then some .se else
  if (a,b) = ("דרומית","מערבית") ∨ (a,b) = ("מערבית","דרומית") then some .sw else
  if (a,b) = ("מערבית","צפונית") ∨ (a,b) = ("צפונית","מערבית") then some .nw else
  if (a,b) = ("צפונית","מזרחית") ∨ (a,b) = ("מזרחית","צפונית") then some .ne else none

def parse : List String → List Corner
  | a :: b :: rest => (decode a b).toList ++ parse rest
  | _ => []
def route (p : Person) := if p = «rabbi-akiva» then parse (text.take 8) else
  if p = «rabbi-yose-hagelili» then parse (text.drop 16) else []

theorem reverse : route «rabbi-akiva» = (route «rabbi-yose-hagelili»).reverse ∧
    (route «rabbi-akiva»).length = 4 ∧ (route «rabbi-akiva»).Nodup := by decide

theorem extremes :
    (route «rabbi-akiva»).head? = (route «rabbi-yose-hagelili»).getLast? ∧
    (route «rabbi-yose-hagelili»).head? = (route «rabbi-akiva»).getLast? ∧ (route «rabbi-yose-hagelili»).head? ≠ (route «rabbi-akiva»).head? := by decide

theorem coverage (c : Corner) : c ∈ route «rabbi-akiva» ∧ c ∈ route «rabbi-yose-hagelili» := by cases c <;> decide

end Talmud.AltarCornerReadings
