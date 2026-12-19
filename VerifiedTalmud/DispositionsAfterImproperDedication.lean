import VerifiedTalmud.Catalog
/-! 66a:4. Classify the items in the citation Rava brings for the concern about mishap. Specific mention of metal limits the preceding general reference to vessels. The baraita treats the animal separately. Distinguish the historical categories without extending this exceptional account beyond its stated context. -/
namespace Talmud.DispositionsAfterImproperDedication
open Catalog

def words : List String := ["ואם", "הקדיש", "והעריך", "והחרים", "בהמה", "תיעקר", "פירות", "כסות", "וכלים", "ירקבו", "מעות", "וכלי", "מתכות", "יוליך", "הנאה", "לים", "המלח", "ואי", "זה", "הוא", "עיקור", "נועל", "דלת", "לפניה", "והיא", "מתה", "מאליה"]

def context66ap3 : List String := ["אלא", "אמר", "רבא", "גזירה", "משום", "תקלה", "(דתנן)", "אין", "מקדישין", "ואין", "מעריכין", "ואין", "מחרימין", "בזמן", "הזה"]
inductive Item where
  | animal | produce | garment | ordinaryVessel | money | metalVessel
  deriving DecidableEq
inductive Disposition where
  | animalCase | decay | sea
  deriving DecidableEq
def assigned : Item → Disposition
  | .animal => .animalCase
  | .money | .metalVessel => .sea
  | _ => .decay
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context66ap3.drop 1).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (x : Item) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["ואם", "הקדיש", "והעריך", "והחרים"] ∧
     (words.drop 6).take 4 = ["פירות", "כסות", "וכלים", "ירקבו"] ∧
     (words.drop 10).take 7 = ["מעות", "וכלי", "מתכות", "יוליך", "הנאה", "לים", "המלח"]) ∧
    (((context66ap3.drop 7).take 8 = ["אין", "מקדישין", "ואין", "מעריכין", "ואין", "מחרימין", "בזמן", "הזה"]) ∧ ((assigned x = .sea ↔ x = .money ∨ x = .metalVessel) ∧ assigned .ordinaryVessel ≠ assigned .metalVessel)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (x : Item) :
    (inPassage «rava» = true ∧
     (words.drop 4).take 2 = ["בהמה", "תיעקר"] ∧
     (words.drop 17).take 4 = ["ואי", "זה", "הוא", "עיקור"]) ∧
    (((context66ap3.drop 7).take 8 = ["אין", "מקדישין", "ואין", "מעריכין", "ואין", "מחרימין", "בזמן", "הזה"]) ∧ ((assigned x ≠ .sea ∧ assigned x ≠ .decay) ↔ x = .animal)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.DispositionsAfterImproperDedication
