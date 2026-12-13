import VerifiedTalmud.Catalog
/-! 4a:14–15. Under the combined reading for Rabbi Joshua, count the two operations consecutively. The shorter threshold alone is met at some time exactly when drinking adds time. Take the mixing time as fixed and require the preceding tick to lie strictly between the thresholds in the sense of meeting only the first. -/
namespace Talmud.JoshuaMixAndDrink
open Catalog

def paragraph14 : List String := ["התם", "אמר", "ר\"א", "כדי", "מזיגת", "הכוס", "הכא", "כדי", "חזרת", "דקל", "אידי", "ואידי", "חד", "שיעורא", "הוא"]
def paragraph15 : List String := ["התם", "א\"ר", "יהושע", "כדי", "לשתותו", "הכא", "אמר", "כדי", "מזיגת", "הכוס", "אימא", "כדי", "למזוג", "ולשתות", "ולימא", "אידי", "ואידי", "חד", "שיעורא", "הוא", "א\"כ", "היינו", "ר\"א"]

def words : List String := paragraph14 ++ paragraph15
def betweenMeasures (mix drink elapsed : Nat) := mix ≤ elapsed ∧ elapsed < mix + drink

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 17).take 1 = ["יהושע"]) else
  false

theorem textualCase (mix drink : Nat) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 3).take 3 = ["כדי", "מזיגת", "הכוס"] ∧
     (words.drop 25).take 4 = ["אימא", "כדי", "למזוג", "ולשתות"]) ∧
    ((∃ elapsed, betweenMeasures mix drink elapsed) ↔ 0 < drink) := by
  refine ⟨by decide, ?_⟩
  unfold betweenMeasures
  constructor
  · rintro ⟨e, h⟩
    omega
  · intro h
    exact ⟨mix, by omega⟩

theorem consequence (mix drink t : Nat) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 10).take 5 = ["אידי", "ואידי", "חד", "שיעורא", "הוא"] ∧
     (words.drop 35).take 3 = ["א\"כ", "היינו", "ר\"א"]) ∧
    ((betweenMeasures mix drink t ∧ mix + drink ≤ t + 1) ↔ (0 < drink ∧ mix + drink = t + 1)) := by
  refine ⟨by decide, ?_⟩
  unfold betweenMeasures
  omega

end Talmud.JoshuaMixAndDrink
