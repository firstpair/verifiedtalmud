import VerifiedTalmud.Catalog
/-! 35b:3–4. In a locality where pressing is customary, unfinished figs retain the casual eating allowance absent another trigger. The majority practice leaves individual uncertainty. Compare casual eating and a regular meal for the same purchase. -/
namespace Talmud.PressedFigsAndDoubtfulTithes
open Catalog

def paragraph3 : List String := ["מקח", "(כדתנן)", "הלוקח", "תאנים", "מעם", "הארץ", "במקום", "שרוב", "בני", "אדם", "דורסין", "אוכל", "מהן", "עראי", "ומעשרן", "דמאי"]
def paragraph4 : List String := ["שמע", "מינה", "תלת", "ש\"מ", "מקח", "אינה", "קובעת", "אלא", "בדבר", "שנגמרה", "מלאכתו", "וש\"מ", "רוב", "עמי", "הארץ", "מעשרין", "הן", "וש\"מ", "מעשרין", "דמאי", "מעמי", "הארץ", "אפי'", "בדבר", "שלא", "נגמרה", "מלאכתו"]

def words : List String := paragraph3 ++ paragraph4
abbrev fixedBySale (sold finished : Bool) := sold && finished
abbrev titheDoubt (uncertain regularMeal : Bool) := uncertain && regularMeal

theorem textualCase (s : Bool) :
    ((words.drop 6).take 8 = ["במקום", "שרוב", "בני", "אדם", "דורסין", "אוכל", "מהן", "עראי"] ∧
     (words.drop 20).take 7 = ["מקח", "אינה", "קובעת", "אלא", "בדבר", "שנגמרה", "מלאכתו"]) ∧
    (fixedBySale s false = false ∧ fixedBySale true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    ((words.drop 28).take 5 = ["רוב", "עמי", "הארץ", "מעשרין", "הן"] ∧
     (words.drop 34).take 9 = ["מעשרין", "דמאי", "מעמי", "הארץ", "אפי'", "בדבר", "שלא", "נגמרה", "מלאכתו"]) ∧
    (fixedBySale true false = false ∧ titheDoubt true false = false ∧ titheDoubt true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PressedFigsAndDoubtfulTithes
