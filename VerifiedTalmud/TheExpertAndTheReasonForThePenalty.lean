import VerifiedTalmud.Catalog
import VerifiedTalmud.FirstbornSlaughteredWithoutAnExpert
/-! 28a:15. Rav Naḥman bar Yitzḥak continues at 28b:1. Rabbi Meir’s wording points to slaughter without expert approval. A genuine blemish and lack of approval can coexist. Intersect the prohibition test with the valid-blemish test in the next folio’s model. This isolates the case where uncertainty about the blemish cannot explain the prohibition. -/
namespace Talmud.TheExpertAndTheReasonForThePenalty
open Catalog

def words : List String := ["אמר", "רב", "נחמן", "בר", "יצחק"]

abbrev bar1400 := Talmud.FirstbornSlaughteredWithoutAnExpert.forbidden
abbrev penalty1400 := Talmud.FirstbornSlaughteredWithoutAnExpert.isPenalty
abbrev reason1400 := (Talmud.FirstbornSlaughteredWithoutAnExpert.words.drop 6).take 7

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 1).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 0).take 5 = ["אמר", "רב", "נחמן", "בר", "יצחק"]) ∧
    (reason1400 = ["הואיל","ונשחט","שלא","על","פי","מומחה","אסור"] ∧ bar1400 true false = true ∧ penalty1400 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m a b : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 1).take 4 = ["רב", "נחמן", "בר", "יצחק"]) ∧
    ((bar1400 m a = true ∧ penalty1400 m b = true) ↔ m = true ∧ a = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases a <;> cases b <;> decide

end Talmud.TheExpertAndTheReasonForThePenalty
