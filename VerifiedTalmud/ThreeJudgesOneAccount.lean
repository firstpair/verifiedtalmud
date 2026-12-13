import VerifiedTalmud.Catalog
/-! 16a:9. Filtering the three named positions by acceptance of her statement leaves Rabban Gamliel and Rabbi Eliezer in textual order. Count reported positions only. Removing either of the two who credit her leaves one on each side. This does not decide the case. -/
namespace Talmud.ThreeJudgesOneAccount
open Catalog

def words : List String := ["ואלא", "אהא", "היא", "אומרת", "מוכת", "עץ", "אני", "והוא", "אומר", "לא", "כי", "אלא", "דרוסת", "איש", "את", "ר\"ג", "ור\"א", "אומרים", "נאמנת", "ורבי", "יהושע", "אומר", "לא", "מפיה", "אנו", "חיין", "התם", "מאי", "מגו", "איכא"]

def credit (sage : Person) := decide (sage = «rabban-gamliel» ∨ sage = «rabbi-eliezer-b-hyrcanus»)
def votes : List Person := [«rabban-gamliel», «rabbi-eliezer-b-hyrcanus», «rabbi-yehoshua-b-hananyah»]

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 15).take 1 = ["ר\"ג"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 16).take 1 = ["ור\"א"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 19).take 2 = ["ורבי", "יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 15).take 4 = ["ר\"ג", "ור\"א", "אומרים", "נאמנת"] ∧
     (words.drop 22).take 4 = ["לא", "מפיה", "אנו", "חיין"]) ∧
    (votes.filter credit = [«rabban-gamliel», «rabbi-eliezer-b-hyrcanus»] ∧ votes.filter (fun p => !credit p) = [«rabbi-yehoshua-b-hananyah»]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 18).take 1 = ["נאמנת"] ∧
     (words.drop 26).take 4 = ["התם", "מאי", "מגו", "איכא"]) ∧
    (∀ p ∈ [«rabban-gamliel», «rabbi-eliezer-b-hyrcanus»], ((votes.erase p).filter credit).length = 1 ∧ (votes.erase p).length = 2) := by
  refine ⟨by decide, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  intro p h
  rcases h with rfl | rfl <;> decide

end Talmud.ThreeJudgesOneAccount
