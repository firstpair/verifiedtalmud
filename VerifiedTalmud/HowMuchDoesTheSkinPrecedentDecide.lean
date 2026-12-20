import VerifiedTalmud.Catalog
/-! 77a:8. After Ravina’s questions to Rava and Rav Huna son of Rav Yehoshua’s explanation, the proposed proof from Ulla in Rabbi Yoḥanan’s name concerns the peeling case. Treat relevance as distinct from deciding the outcome. Compare reliance on skin without a condition to restricting it to the attachment mentioned in the reply. Only the peeling case without that condition separates the inferences. -/
namespace Talmud.HowMuchDoesTheSkinPrecedentDecide
open Catalog

def words : List String := ["איבעיא", "להו", "ניקב", "מהו", "נקלף", "מהו", "נסדק", "מהו", "ניטל", "שליש", "התחתון", "מהו"]
def context77ap7 : List String := ["א\"ל", "רבינא", "לרבא", "מתלקט", "מה", "מתרוסס", "מהו", "מתמסמס", "מהו", "היכי", "דמי", "מתמסמס", "אמר", "רב", "הונא", "בריה", "דרב", "יהושע", "כל", "שהרופא", "קודרו"]
def context77ap9 : List String := ["ת\"ש", "דאמר", "עולא", "אמר", "ר'", "יוחנן", "עור", "הרי", "הוא", "כבשר", "דלמא", "דקנה", "משכא", "דידיה"]


inductive Question where
  | perforated | peeled | splitFlesh | lowerThird
  deriving DecidableEq
def reached (attached broad : Bool) (q : Question) := q = .peeled ∧ (attached = true ∨ broad = true)

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((context77ap7.drop 1).take 1 = ["רבינא"]) else
  if p = «rava» then decide ((context77ap7.drop 2).take 1 = ["לרבא"]) else
  if p = «ulla» then decide ((context77ap9.drop 2).take 1 = ["עולא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context77ap9.drop 5).take 1 = ["יוחנן"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((context77ap7.drop 13).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem scope (q : Question) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 10 = ["ניקב", "מהו", "נקלף", "מהו", "נסדק", "מהו", "ניטל", "שליש", "התחתון", "מהו"]) ∧
    ((∃ a b, reached a b q) ↔ q = .peeled) := by
  refine ⟨by decide, ?_⟩
  simp [reached]

theorem qualification (a : Bool) (q : Question) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context77ap9.drop 10).take 4 = ["דלמא", "דקנה", "משכא", "דידיה"] ∧
     (words.drop 4).take 2 = ["נקלף", "מהו"]) ∧
    ((reached a true q ∧ ¬reached a false q) ↔ q = .peeled ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> simp [reached]

end Talmud.HowMuchDoesTheSkinPrecedentDecide
