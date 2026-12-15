import VerifiedTalmud.Catalog
/-! 80b:13. Restrict the roles to owner and officiating priest in the offerings under discussion. Both readings include the owner. Compare the scope of the hidden impurity rule without deciding Rami’s question. -/
namespace Talmud.RamiBarHamasQuestionAboutThePriest
open Catalog

def words : List String := ["נטמא", "טומאת", "התהום", "וכו'", "בעי", "רמי", "בר", "חמא", "כהן", "המרצה", "בקרבנותיהן", "הותרה", "לו", "טומאת", "התהום", "או", "לא", "מי", "אמרינן", "כי", "גמירי", "טומאת", "התהום", "בבעלים", "בכהן", "לא", "גמירי", "או", "דילמא", "בזבחא", "גמירי", "לא", "שנא", "בכהן", "ול\"ש", "בבעלים"]

abbrev questioner := «rami-b-hama»
abbrev covered (offeringWide priest : Bool) := offeringWide || !priest

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 5).take 3 = ["רמי", "בר", "חמא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 4).take 7 = ["בעי", "רמי", "בר", "חמא", "כהן", "המרצה", "בקרבנותיהן"] ∧
     (words.drop 23).take 4 = ["בבעלים", "בכהן", "לא", "גמירי"]) ∧
    (questioner = «rami-b-hama» ∧ covered w false = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (p : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 27).take 9 = ["או", "דילמא", "בזבחא", "גמירי", "לא", "שנא", "בכהן", "ול\"ש", "בבעלים"]) ∧
    (covered true p ≠ covered false p ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.RamiBarHamasQuestionAboutThePriest
