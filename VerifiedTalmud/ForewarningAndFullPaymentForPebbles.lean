import VerifiedTalmud.Catalog
/-! 18b:2. Use half-damage units and the tannaitic attribution of the baraita. Assume the forewarning rule is available. Compare the two positions in this proposed reconstruction only. -/
namespace Talmud.ForewarningAndFullPaymentForPebbles
open Catalog

def words : List String := ["אלא", "כי", "קאמר", "רבי", "אלעזר", "נזק", "שלם", "כגון", "דאייעד", "ובהא", "קמיפלגי", "מר", "סבר", "יש", "העדאה", "לצרורות", "ומר", "סבר", "אין", "העדאה", "לצרורות"]

abbrev units (recognizes warned : Bool) := if recognizes && warned then 2 else 1
abbrev fullView := «rabbi-elazar-b-shamua»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 3).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 1).take 8 = ["כי", "קאמר", "רבי", "אלעזר", "נזק", "שלם", "כגון", "דאייעד"]) ∧
    (fullView = «rabbi-elazar-b-shamua» ∧ (units true w = 2 ↔ w = true)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 11).take 10 = ["מר", "סבר", "יש", "העדאה", "לצרורות", "ומר", "סבר", "אין", "העדאה", "לצרורות"]) ∧
    (units true w ≠ units false w ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ForewarningAndFullPaymentForPebbles
