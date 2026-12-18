import VerifiedTalmud.Catalog
/-! 80a:13. Rav Yosef at 80a:11 praises Abaye’s answer at 80a:12. Model the intermediate legal status by a half-open time interval with ordered boundaries. Abaye’s direct transition leaves every earlier time before both boundaries and every later time at or beyond both. Moving both together preserves exclusion. -/
namespace Talmud.PassingDirectlyToAdulthood
open Catalog

def words : List String := ["א\"ל", "כל", "כי", "הני", "מילי", "מעלייתא", "יתאמרו", "משמאי", "דתניא", "אין", "הסריס", "נידון", "כבן", "סורר", "ומורה", "לפי", "שאין", "בן", "סורר", "ומורה", "נידון", "אלא", "בחתימת", "זקן", "התחתון", "ואין", "אילונית", "נידונית", "כנערה", "המאורסה", "שמקטנותה", "יצתה", "לבגר"]

def context80ap12 : List String := ["אמר", "ליה", "אביי", "מקטנותה", "יצתה", "לבגר"]
def context80ap11 : List String := ["מתקיף", "לה", "רב", "יוסף", "לרב", "אילונית", "לרבי", "מאיר", "יהא", "לה", "קנס"]
abbrev middle2096 (start finish t : Nat) := start ≤ t ∧ t < finish
def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context80ap12.drop 2).take 1 = ["אביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((context80ap11.drop 2).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 8 = ["א\"ל", "כל", "כי", "הני", "מילי", "מעלייתא", "יתאמרו", "משמאי"] ∧
     (words.drop 30).take 3 = ["שמקטנותה", "יצתה", "לבגר"]) ∧
    (a ≤ b → ((∀ t, ¬ middle2096 a b t) ↔ a = b)) := by
  refine ⟨by decide, ?_⟩
  unfold middle2096
  intro hab
  constructor
  · intro h
    have first := h a
    omega
  · intro heq t
    omega

theorem consequence (a d t : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 25).take 8 = ["ואין", "אילונית", "נידונית", "כנערה", "המאורסה", "שמקטנותה", "יצתה", "לבגר"]) ∧
    (¬ middle2096 (a-d) (a-d) t) := by
  refine ⟨by decide, ?_⟩
  unfold middle2096
  omega

end Talmud.PassingDirectlyToAdulthood
