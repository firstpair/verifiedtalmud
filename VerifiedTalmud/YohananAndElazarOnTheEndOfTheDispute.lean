import VerifiedTalmud.Catalog
/-! 81a:7. Following the parallel English, read the abbreviation as Shimon ben Lakish. Compare a dispute confined to the initial stage with the alternative that extends it. Only the later stage distinguishes them. The second report is attributed alternatively to Yohanan or Elazar. Agreement in this two-stage comparison occurs exclusively at the later stage on the restricted reading. -/
namespace Talmud.YohananAndElazarOnTheEndOfTheDispute
open Catalog

def words : List String := ["וכן", "אמר", "ר\"ש", "לא", "שנו", "אלא", "תחלת", "חטאת", "ועולה", "אבל", "סוף", "חטאת", "ועולה", "דברי", "הכל", "מקום", "עולה", "מקום", "שירים", "א\"ר", "יוחנן", "ואיתימא", "רבי", "אלעזר", "עדיין", "היא", "מחלוקת"]

def disputed (extended finalStage : Bool) := extended || !finalStage

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 2).take 1 = ["ר\"ש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 20).take 1 = ["יוחנן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 23).take 1 = ["אלעזר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 3).take 6 = ["לא", "שנו", "אלא", "תחלת", "חטאת", "ועולה"] ∧
     (words.drop 9).take 6 = ["אבל", "סוף", "חטאת", "ועולה", "דברי", "הכל"] ∧
     (words.drop 24).take 3 = ["עדיין", "היא", "מחלוקת"]) ∧
    (disputed true s ≠ disputed false s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (e s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 13).take 2 = ["דברי", "הכל"] ∧
     (words.drop 21).take 3 = ["ואיתימא", "רבי", "אלעזר"] ∧
     (words.drop 24).take 3 = ["עדיין", "היא", "מחלוקת"]) ∧
    (disputed e s = false ↔ e = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases s <;> decide

end Talmud.YohananAndElazarOnTheEndOfTheDispute
