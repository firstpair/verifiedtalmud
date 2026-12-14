import VerifiedTalmud.Catalog
/-! 129a:13. A true flag means the material served the function of wood. Only function is compared. -/
namespace Talmud.SeedRoofingImpurity
open Catalog

def words : List String := ["אמר", "רב", "מתנה", "הרי", "אמרו", "בית", "שסככו", "בזרעים", "טהרו", "טומאתו", "לאו", "דאורייתא", "דאי", "סלקא", "דעתך", "דאורייתא", "מצינו", "לזרעים", "שמטמא", "טומאה", "חמורה", "כששימש", "מעשה", "עץ", "שימש:"]

abbrev severe (servedAsWood : Bool) := servedAsWood

def inPassage (p : Person) : Bool :=
  if p = «rav-matenah» then decide ((words.drop 2).take 1 = ["מתנה"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-matenah» = true ∧
     (words.drop 21).take 4 = ["כששימש", "מעשה", "עץ", "שימש:"]) ∧
    (severe w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-matenah» = true ∧
     (words.drop 5).take 4 = ["בית", "שסככו", "בזרעים", "טהרו"]) ∧
    (severe a ≠ severe b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SeedRoofingImpurity
