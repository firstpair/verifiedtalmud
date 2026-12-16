import VerifiedTalmud.Catalog
/-! 78b:23–24. Meir distinguishes defects already present from those arising later. Restrict this comparison to distinct times. For the tereifa case the defect precedes slaughter even when detection comes after it. Using discovery time would reverse the classification. -/
namespace Talmud.TimingOfDisqualificationInMeirsBreadRule
open Catalog

def paragraph23 : List String := ["גמ׳", "מתניתין", "מני", "רבי", "מאיר"]
def paragraph24 : List String := ["דתניא", "זה", "הכלל", "כל", "שפיסולו", "קודם", "שחיטה", "לא", "קדש", "הלחם", "פיסולו", "אחר", "שחיטה", "קדש", "הלחם", "שחטה", "חוץ", "לזמנה", "וחוץ", "למקומה", "קדש", "הלחם", "שחטה", "ונמצאת", "טריפה", "לא", "קדש", "הלחם"]

def words : List String := paragraph23 ++ paragraph24
abbrev bread118 (defect cutting : Nat) := cutting < defect

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 3).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase (d c : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 1).take 4 = ["מתניתין", "מני", "רבי", "מאיר"] ∧
     (words.drop 8).take 7 = ["כל", "שפיסולו", "קודם", "שחיטה", "לא", "קדש", "הלחם"] ∧
     (words.drop 15).take 5 = ["פיסולו", "אחר", "שחיטה", "קדש", "הלחם"]) ∧
    (d ≠ c → (¬ bread118 d c ↔ d < c)) := by
  refine ⟨by decide, ?_⟩
  unfold bread118
  omega

theorem consequence (d c seen : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 27).take 6 = ["שחטה", "ונמצאת", "טריפה", "לא", "קדש", "הלחם"]) ∧
    (d < c → c < seen → ¬ bread118 d c ∧ bread118 seen c) := by
  refine ⟨by decide, ?_⟩
  unfold bread118
  omega

end Talmud.TimingOfDisqualificationInMeirsBreadRule
