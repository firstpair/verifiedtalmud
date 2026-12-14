import VerifiedTalmud.Catalog
/-! 26a:2–3. A true flag applies Rabbi Eliezer’s standard and a false flag Rabbi Yehoshua’s. Measure the defiled part and the whole remainder in the same units. Either all of it is defiled or strictly less. -/
namespace Talmud.RemainderWhollyImpure
open Catalog

def paragraph2 : List String := ["מתני׳", "נטמאו", "שיריה", "נשרפו", "שיריה", "אבדו", "שיריה", "כמדת", "ר'", "אליעזר", "כשירה", "וכמדת", "רבי", "יהושע", "פסולה:"]
def paragraph3 : List String := ["גמ׳", "אמר", "רב", "והוא", "שנטמאו", "כל", "שיריה", "אבל", "מקצת", "שיריה", "לא"]

def words : List String := paragraph2 ++ paragraph3
abbrev valid (eliezerMeasure : Bool) := eliezerMeasure

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 9).take 1 = ["אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 13).take 1 = ["יהושע"]) else
  if p = «rav» then decide ((words.drop 16).take 3 = ["אמר", "רב", "והוא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rav» = true ∧
     (words.drop 7).take 8 = ["כמדת", "ר'", "אליעזר", "כשירה", "וכמדת", "רבי", "יהושע", "פסולה:"]) ∧
    (valid a ≠ valid b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (d t : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rav» = true ∧
     (words.drop 18).take 8 = ["והוא", "שנטמאו", "כל", "שיריה", "אבל", "מקצת", "שיריה", "לא"]) ∧
    (d ≤ t → (d = t ∨ d < t) ∧ ¬ (d = t ∧ d < t)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.RemainderWhollyImpure
