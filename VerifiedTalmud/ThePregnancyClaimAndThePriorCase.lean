import VerifiedTalmud.Catalog
import VerifiedTalmud.ProofRequiredByYehoshua
/-! 13a:11. The two consecutive cases share twenty words. In the model of the preceding case, Rabban Gamliel and Rabbi Eliezer are exactly the authorities who accept the statement without further proof. The two records can change an authority’s decision only if they differ as to proof and that authority is Rabbi Yehoshua. The result follows from the parallel case. -/
namespace Talmud.ThePregnancyClaimAndThePriorCase
open Catalog

def words : List String := ["היתה", "מעוברת", "ואמרו", "לה", "מה", "טיבו", "של", "עובר", "זה", "מאיש", "פלוני", "וכהן", "הוא", "רבן", "גמליאל", "ורבי", "אליעזר", "אומרים", "נאמנת", "ור'", "יהושע", "אומר", "לא", "מפיה", "אנו", "חיין", "אלא", "הרי", "זו", "בחזקת", "מעוברת", "לנתין", "ולממזר", "עד", "שתביא", "ראיה", "לדבריה:"]

open ProofRequiredByYehoshua

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 13).take 2 = ["רבן", "גמליאל"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 15).take 2 = ["ורבי", "אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 20).take 1 = ["יהושע"]) else
  false

theorem textualCase (p : Person) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 4).take 5 = ["מה", "טיבו", "של", "עובר", "זה"] ∧
     (words.drop 13).take 6 = ["רבן", "גמליאל", "ורבי", "אליעזר", "אומרים", "נאמנת"]) ∧
    ((Talmud.ThePregnancyClaimAndThePriorCase.words.drop 10).take 20 = (ProofRequiredByYehoshua.words.drop 13).take 20 ∧ (accepts p false = true ↔ p = «rabban-gamliel» ∨ p = «rabbi-eliezer-b-hyrcanus»)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide,(ProofRequiredByYehoshua.textualCase p).2⟩

theorem consequence (p : Person) (a b : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 22).take 4 = ["לא", "מפיה", "אנו", "חיין"] ∧
     (words.drop 33).take 4 = ["עד", "שתביא", "ראיה", "לדבריה:"]) ∧
    (accepts p a ≠ accepts p b ↔ p = «rabbi-yehoshua-b-hananyah» ∧ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  have h := (ProofRequiredByYehoshua.consequence p).2
  cases a <;> cases b
  · simp
  · rw [ne_comm,h]; simp
  · rw [h]; simp
  · simp

end Talmud.ThePregnancyClaimAndThePriorCase
