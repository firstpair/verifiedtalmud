import VerifiedTalmud.Catalog
/-! 14b:10–11. Count in half-units. Compare a full measure on both axes with the proposed inclusion of a half measure of food. The difference requires exactly one half-unit of food and at least two half-units of the permitting service. With food fixed at a half measure, admitting at least one half of the service adds exactly the case with one service half. This is a comparison of scope, not an inference of karet from invalidity. -/
namespace Talmud.AbayeAndTheTwoHalfMeasures
open Catalog

def paragraph10 : List String := ["א\"ל", "רבא", "בר", "רב", "חנן", "לאביי", "ואי", "אית", "ליה", "לרבי", "כולו", "מתיר", "וחצי", "אכילה", "לגזור", "חצי", "מתיר", "וחצי", "אכילה", "אטו", "כולו", "מתיר", "וחצי", "אכילה", "דהא", "רבי", "יוסי", "גזר", "ורבנן", "גזרי"]
def paragraph11 : List String := ["ר'", "יוסי", "גזר", "דתנן", "להקטיר", "לבונתה", "למחר", "רבי", "יוסי", "אומר", "פסול", "ואין", "בו", "כרת", "וחכ\"א", "פיגול", "וחייבין", "עליה", "כרת"]

def words : List String := paragraph10 ++ paragraph11
def complete (parts food : Nat) := 2 ≤ parts ∧ 2 ≤ food
def extra (parts food : Nat) := 2 ≤ parts ∧ 1 ≤ food

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 5).take 1 = ["לאביי"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 25).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase (p f : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 10).take 4 = ["כולו", "מתיר", "וחצי", "אכילה"] ∧
     (words.drop 15).take 4 = ["חצי", "מתיר", "וחצי", "אכילה"]) ∧
    ((extra p f ∧ ¬ complete p f) ↔ 2 ≤ p ∧ f = 1) := by
  refine ⟨by decide, ?_⟩
  unfold extra complete
  omega

theorem consequence (p : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 14).take 10 = ["לגזור", "חצי", "מתיר", "וחצי", "אכילה", "אטו", "כולו", "מתיר", "וחצי", "אכילה"] ∧
     (words.drop 40).take 4 = ["פסול", "ואין", "בו", "כרת"]) ∧
    ((1 ≤ p ∧ ¬ extra p 1) ↔ p = 1) := by
  refine ⟨by decide, ?_⟩
  unfold extra
  omega

end Talmud.AbayeAndTheTwoHalfMeasures
