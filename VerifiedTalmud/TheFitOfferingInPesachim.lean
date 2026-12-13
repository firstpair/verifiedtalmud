import VerifiedTalmud.Catalog
/-! 72b:4. Among Rabbi Eliezer and Rabbi Yehoshua on these other offerings, exemption uniquely determines both the teacher and the fitness of the offering. In this two-teacher comparison only Rabbi Yehoshua imposes liability in the unfit case while exempting the fit case. -/
namespace Talmud.TheFitOfferingInPesachim
open Catalog

def words : List String := ["ושאר", "כל", "הזבחים", "ששחטן", "לשום", "פסח", "אם", "אינן", "ראויין", "חייב", "ואם", "ראויין", "רבי", "אליעזר", "מחייב", "חטאת", "ורבי", "יהושע", "פוטר:", "מאן", "תנא", "דשני", "ליה", "בין", "ראויין", "לשאינן", "ראויין"]

def liable (teacher : Person) (fit : Bool) := teacher = «rabbi-eliezer-b-hyrcanus» ∨ (teacher = «rabbi-yehoshua-b-hananyah» ∧ fit = false)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 12).take 2 = ["רבי", "אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 16).take 2 = ["ורבי", "יהושע"]) else
  false

theorem textualCase (p : Person) (f : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 6).take 13 = ["אם", "אינן", "ראויין", "חייב", "ואם", "ראויין", "רבי", "אליעזר", "מחייב", "חטאת", "ורבי", "יהושע", "פוטר:"]) ∧
    ((p = «rabbi-eliezer-b-hyrcanus» ∨ p = «rabbi-yehoshua-b-hananyah») → (¬ liable p f ↔ p = «rabbi-yehoshua-b-hananyah» ∧ f = true)) := by
  refine ⟨by decide, ?_⟩
  rintro (rfl|rfl) <;> cases f <;> simp [liable] <;> decide

theorem consequence (p : Person) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 19).take 8 = ["מאן", "תנא", "דשני", "ליה", "בין", "ראויין", "לשאינן", "ראויין"]) ∧
    ((liable p false ∧ ¬ liable p true) ↔ p = «rabbi-yehoshua-b-hananyah») := by
  refine ⟨by decide, ?_⟩
  by_cases h : p = «rabbi-yehoshua-b-hananyah»
  · subst p
    simp [liable]
    decide
  · simp [liable,h]

end Talmud.TheFitOfferingInPesachim
