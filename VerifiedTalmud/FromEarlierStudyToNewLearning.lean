import VerifiedTalmud.Catalog
/-! 46b:1. The attribution on 46a is to Rabbi Zeira or alternatively Rabbi Ḥanina bar Pappa. Model the positive clause as a step from present to future hearing. Assume it applies at each successive occasion. The alternative reads earlier review as sufficient for hearing something new. Taken alone this implication cannot establish review from new hearing. The negative clause belongs to the preceding formulation. -/
namespace Talmud.FromEarlierStudyToNewLearning
open Catalog

def words : List String := ["מחזיק", "מלא", "אינו", "מחזיק", "אבל", "מדת", "הקב\"ה", "מלא", "מחזיק", "ריקן", "אינו", "מחזיק", "שנא'", "(דברים", "כח,", "א)", "והיה", "אם", "שמוע", "תשמע", "וגו'", "אם", "שמוע", "תשמע", "ואם", "לאו", "לא", "תשמע", "ד\"א", "אם", "שמוע", "בישן", "תשמע", "בחדש", "(דברים", "ל,", "יז)", "ואם", "יפנה", "לבבך", "שוב", "לא", "תשמע:"]

abbrev hearing918 (heard : Nat → Prop) := ∀ n, heard n → heard (n+1)

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 1 = ["מחזיק"]) else
  if p = «rabbi-hanina-b-pappa» then decide ((words.drop 1).take 3 = ["מלא", "אינו", "מחזיק"]) else
  false

theorem textualCase (heard : Nat → Prop) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-hanina-b-pappa» = true ∧
     (words.drop 21).take 7 = ["אם", "שמוע", "תשמע", "ואם", "לאו", "לא", "תשמע"]) ∧
    (hearing918 heard → heard 0 → ∀ n, heard n) := by
  refine ⟨by decide, ?_⟩
  intro h start n
  induction n with
  | zero => exact start
  | succ k ih => exact h k ih

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-hanina-b-pappa» = true ∧
     (words.drop 28).take 6 = ["ד\"א", "אם", "שמוע", "בישן", "תשמע", "בחדש"]) ∧
    (¬ (∀ review fresh : Prop, (review → fresh) → fresh → review)) := by
  refine ⟨by decide, ?_⟩
  intro h
  exact h False True (fun _ => trivial) trivial

end Talmud.FromEarlierStudyToNewLearning
