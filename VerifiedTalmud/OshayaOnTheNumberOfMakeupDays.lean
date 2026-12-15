import VerifiedTalmud.Catalog
/-! 18a:1. Rabbi Elazar reports Rabbi Oshaya. The fragment names the speakers and the aligned English supplies the number seven. Using the edition’s count as a premise, number the first day one. Exactly the first seven positive day numbers belong to the interval. -/
namespace Talmud.OshayaOnTheNumberOfMakeupDays
open Catalog

def words : List String := ["לא", "ידענא", "כמה", "קא", "משמע", "לן", "דרבי", "אלעזר", "א\"ר", "אושעיא"]

abbrev transmission : Person × Person := («rabbi-elazar-b-pedat»,«rabbi-oshaya»)
abbrev withinWeek (day : Nat) := decide (1 ≤ day ∧ day ≤ 7)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 6).take 2 = ["דרבי", "אלעזר"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 9).take 1 = ["אושעיא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 0).take 3 = ["לא", "ידענא", "כמה"] ∧
     (words.drop 6).take 4 = ["דרבי", "אלעזר", "א\"ר", "אושעיא"]) ∧
    (transmission.1 = «rabbi-elazar-b-pedat» ∧ transmission.2 = «rabbi-oshaya») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 2).take 4 = ["כמה", "קא", "משמע", "לן"]) ∧
    (withinWeek (n+1) = true ↔ n < 7) := by
  refine ⟨by decide, ?_⟩
  simp [withinWeek]; omega

end Talmud.OshayaOnTheNumberOfMakeupDays
