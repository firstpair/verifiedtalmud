import VerifiedTalmud.Catalog
/-! 129a:11–12. The first flag marks fat of a carcass, the second that it is in villages, where such fat is not usually eaten. Rav Pappa cites the teaching that it needs designation and preparation with liquid. The first flag marks the fat while it protects the kidney, the second designation as food. While it served the kidney it served as wood, not as food; it counts as food only once designated and no longer serving that role. -/
namespace Talmud.CarcassFatServedAsWood
open Catalog

def paragraph11 : List String := ["א\"ל", "רב", "פפא", "לרבא", "הא", "דתניא", "חלב", "נבלה", "בכפרים", "צריך", "מחשבה", "והכשר", "טומאתו", "אגב", "כוליא", "לאו", "דאורייתא", "דאי", "סלקא", "דעתך", "דאורייתא", "מצינו", "לאוכל", "שמטמא", "טומאה", "חמורה"]
def paragraph12 : List String := ["כששימש", "מעשה", "עץ", "שימש"]

def words : List String := paragraph11 ++ paragraph12
abbrev needsDesignation (carcassFat inVillages : Bool) := carcassFat && inVillages
abbrev countsAsFood (protectingKidney designated : Bool) := !protectingKidney && designated

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 3 = ["א\"ל", "רב", "פפא"]) else
  if p = «rava» then decide ((words.drop 3).take 1 = ["לרבא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 6 = ["חלב", "נבלה", "בכפרים", "צריך", "מחשבה", "והכשר"]) ∧
    (needsDesignation true true = true ∧ needsDesignation true false = false ∧ needsDesignation false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 26).take 4 = ["כששימש", "מעשה", "עץ", "שימש"]) ∧
    (countsAsFood true d = false ∧ countsAsFood false true = true ∧ countsAsFood false false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.CarcassFatServedAsWood
