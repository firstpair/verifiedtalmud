import VerifiedTalmud.Catalog
/-! 24b:15. Classify the four pursuits for testimony under Rabbi Yehuda’s qualification in 24b:17. Other activity carries no disqualification from this list. For each listed activity the stated qualification removes this ground for exclusion when the person also has another occupation. -/
namespace Talmud.WitnessTradesAndOtherWork
open Catalog

def words : List String := ["מתני׳", "ואלו", "הן", "הפסולין", "המשחק", "בקובי'", "והמלוה", "בריבית", "ומפריחי", "יונים", "וסוחרי", "שביעית"]

def context24bp17 : List String := ["א\"ר", "יהודה", "אימתי", "בזמן", "שאין", "להן", "אומנות", "אלא", "הוא", "אבל", "יש", "להן", "אומנות", "שלא", "הוא", "כשרין:"]
inductive Trade where
  | dice | interest | pigeons | seventhYear | other
  deriving DecidableEq
def excluded (activity : Trade) (anotherTrade : Bool) :=
  decide (activity ≠ .other) && !anotherTrade
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context24bp17.drop 0).take 2 = ["א\"ר", "יהודה"]) else
  false

theorem textualCase (a : Trade) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 11 = ["ואלו", "הן", "הפסולין", "המשחק", "בקובי'", "והמלוה", "בריבית", "ומפריחי", "יונים", "וסוחרי", "שביעית"]) ∧
    (((context24bp17.drop 3).take 13 = ["בזמן", "שאין", "להן", "אומנות", "אלא", "הוא", "אבל", "יש", "להן", "אומנות", "שלא", "הוא", "כשרין:"]) ∧ (excluded a false = true ↔ a = .dice ∨ a = .interest ∨ a = .pigeons ∨ a = .seventhYear)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Trade) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 2 = ["וסוחרי", "שביעית"]) ∧
    (((context24bp17.drop 3).take 13 = ["בזמן", "שאין", "להן", "אומנות", "אלא", "הוא", "אבל", "יש", "להן", "אומנות", "שלא", "הוא", "כשרין:"]) ∧ (excluded a true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [excluded]

end Talmud.WitnessTradesAndOtherWork
