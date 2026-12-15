import VerifiedTalmud.Catalog
/-! 16a:22–23. Every seven years it changes form: bat, then arpad, then kimosh, then thorn, then demon, five changes in thirty-five years. Animals 0–4 are the wolf, lion, bear, leopard and bardelas, which are forewarned from the outset; animal 5 is the hyena. Rabbi Meir (ר״מ) adds the hyena. -/
namespace Talmud.HyenaAfterSevenYears
open Catalog

def paragraph22 : List String := ["דתניא", "צבוע", "זכר", "לאחר", "שבע", "שנים", "נעשה", "עטלף", "עטלף", "לאחר", "שבע", "שנים", "נעשה", "ערפד", "ערפד", "לאחר", "ז'", "שנים", "נעשה", "קימוש", "קימוש", "לאחר", "שבע", "שנים", "נעשה", "חוח", "חוח", "לאחר", "שבע", "שנים", "נעשה", "שד", "שדרו", "של", "אדם", "לאחר", "שבע", "שנים", "נעשה", "נחש", "והני", "מילי", "דלא", "כרע", "במודים"]
def paragraph23 : List String := ["אמר", "מר", "ר\"מ", "אומר", "אף", "הצבוע"]

def words : List String := paragraph22 ++ paragraph23
abbrev stageAfter (years : Nat) : Nat := years / 7
abbrev forewarned (animal : Nat) (followsMeir : Bool) : Bool := decide (animal < 5) || (decide (animal = 5) && followsMeir)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 47).take 2 = ["ר\"מ", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 1).take 7 = ["צבוע", "זכר", "לאחר", "שבע", "שנים", "נעשה", "עטלף"]) ∧
    (stageAfter 7 = 1 ∧ stageAfter 34 = 4 ∧ stageAfter 35 = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 47).take 4 = ["ר\"מ", "אומר", "אף", "הצבוע"]) ∧
    (forewarned 5 true = true ∧ forewarned 5 false = false ∧ forewarned 0 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HyenaAfterSevenYears
