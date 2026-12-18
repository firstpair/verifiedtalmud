import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 104a:4. Taking each negative clause as a requirement on eligibility, the two clauses together say that blood and flesh must have the same eligibility status. Neither clause asserts that both are available. Requiring flesh to depend on blood alone would still allow the blood to be eligible without the flesh. That is precisely what adding the reciprocal requirement excludes. -/
namespace Talmud.BloodAndFleshMutualConditions
open Catalog

def words : List String := ["לימא", "בדרבי", "אליעזר", "ורבי", "יהושע", "קמיפלגי", "(דברים", "יב,", "כז)", "ועשית", "עולותיך", "הבשר", "והדם", "רבי", "יהושע", "אומר", "אם", "אין", "דם", "אין", "בשר", "אם", "אין", "בשר", "אין", "דם"]

def compatible (blood flesh : Bool) := (!blood || flesh) && (!flesh || blood)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 13).take 2 = ["רבי", "יהושע"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 3 = ["בדרבי", "אליעזר", "ורבי"]) else
  false

theorem textualCase (b f : Bool) :
    (participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    ((inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 16).take 10 = ["אם", "אין", "דם", "אין", "בשר", "אם", "אין", "בשר", "אין", "דם"]) ∧
    (compatible b f = true ↔ b = f)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> cases f <;> decide

theorem consequence (b f : Bool) :
    (participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    ((inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 9).take 4 = ["ועשית", "עולותיך", "הבשר", "והדם"] ∧
     (words.drop 16).take 10 = ["אם", "אין", "דם", "אין", "בשר", "אם", "אין", "בשר", "אין", "דם"]) ∧
    (((!f || b) = true ∧ compatible b f = false) ↔ b = true ∧ f = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> cases f <;> decide

end Talmud.BloodAndFleshMutualConditions
