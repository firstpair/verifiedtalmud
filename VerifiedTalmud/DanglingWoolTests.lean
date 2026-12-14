import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 26b:5–6. Take wool whose root is turned toward the head but which is pressed down with the fleece. The third flag selects Reish Lakish’s test, reported by Rabbi Elazar; otherwise Rav Natan bar Oshaya’s. A true flag means every fleece has some loose hairs. -/
namespace Talmud.DanglingWoolTests
open Catalog

def paragraph5 : List String := ["צמר", "המדולדל", "כו':", "היכי", "דמי", "אינו", "נראה", "עם", "הגיזה", "אמר", "רבי", "אלעזר", "אמר", "ריש", "לקיש", "כל", "שעיקרו", "הפוך", "כלפי", "ראשו", "רב", "נתן", "בר", "אושעיא", "אמר", "כל", "שאינו", "מתמעך", "עם", "הגיזה"]
def paragraph6 : List String := ["וריש", "לקיש", "מאי", "טעמא", "לא", "אמר", "כרב", "נתן", "בר", "אושעיא", "אמר", "רבי", "אילעא", "קסבר", "ריש", "לקיש", "לפי", "שאי", "אפשר", "לגיזה", "בלא", "נימין", "המדולדלות:"]

def words : List String := paragraph5 ++ paragraph6
abbrev dangling (rootTowardHead crushesWithFleece lakish : Bool) := if lakish then rootTowardHead else !crushesWithFleece
abbrev natanTestUsable (everyFleeceHasLooseHairs : Bool) := !everyFleeceHasLooseHairs

def inPassage (p : Person) : Bool :=
  if p = «rav-natan-b-oshaya» then decide ((words.drop 21).take 3 = ["נתן", "בר", "אושעיא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 13).take 2 = ["ריש", "לקיש"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 11).take 1 = ["אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rav-natan-b-oshaya» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 15).take 5 = ["כל", "שעיקרו", "הפוך", "כלפי", "ראשו"]) ∧
    (dangling true true true = true ∧ dangling true true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rav-natan-b-oshaya» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 46).take 7 = ["לפי", "שאי", "אפשר", "לגיזה", "בלא", "נימין", "המדולדלות:"]) ∧
    (natanTestUsable e = false ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.DanglingWoolTests
