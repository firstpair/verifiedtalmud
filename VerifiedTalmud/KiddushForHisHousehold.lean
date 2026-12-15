import VerifiedTalmud.Catalog
/-! 101a:1. The flags mark hearing kiddush at the place of the meal and hearing it at all. Those who heard it in the synagogue and ate elsewhere did not even fulfill kiddush. For Rav, kiddush counts only where the meal is eaten, so he recites it at home to fulfill the obligation of his children and household, who heard it in the synagogue but eat at home. -/
namespace Talmud.KiddushForHisHousehold
open Catalog

def words : List String := ["אף", "ידי", "קידוש", "לא", "יצאו", "אלא", "לרב", "למה", "ליה", "לקדושי", "בביתיה", "כדי", "להוציא", "בניו", "ובני", "ביתו"]

abbrev kiddushValid (atMealPlace heard : Bool) : Bool := atMealPlace && heard

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 6).take 1 = ["לרב"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 0).take 5 = ["אף", "ידי", "קידוש", "לא", "יצאו"]) ∧
    (kiddushValid false h = false ∧ kiddushValid true true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 11).take 5 = ["כדי", "להוציא", "בניו", "ובני", "ביתו"]) ∧
    (kiddushValid true true = true ∧ kiddushValid false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KiddushForHisHousehold
