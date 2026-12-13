import VerifiedTalmud.Catalog
/-! 24a:20. Rav Yehuda transmits Shmuel’s ruling in two forms. If the only available resolutions are those attributed to Rabban Gamliel and Rabbi Yehoshua, rejecting the first and selecting the second are equivalent. For an arbitrary collection of possible attributions, the two descriptions agree throughout it exactly if every candidate belongs to the named pair. This separates a rule about two choices from one about an unrestricted list. -/
namespace Talmud.ShmuelAndTheTwoReportsAboutPreparation
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "אין", "הלכה", "כר\"ג", "ואיכא", "דמתני", "לה", "אהא", "דתניא", "ספק", "מוכן", "ר\"ג", "מתיר", "ורבי", "יהושע", "אוסר", "אמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כר'", "יהושע", "ואיכא", "דמתני", "לה", "אהא", "דתניא"]

def resolves (teacher : Person) := teacher = «rabban-gamliel» ∨ teacher = «rabbi-yehoshua-b-hananyah»

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  if p = «rabban-gamliel» then decide ((words.drop 15).take 1 = ["ר\"ג"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 17).take 2 = ["ורבי", "יהושע"]) else
  false

theorem textualCase (p : Person) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 5).take 3 = ["אין", "הלכה", "כר\"ג"] ∧
     (words.drop 13).take 7 = ["ספק", "מוכן", "ר\"ג", "מתיר", "ורבי", "יהושע", "אוסר"] ∧
     (words.drop 25).take 3 = ["הלכה", "כר'", "יהושע"]) ∧
    (resolves p → (p ≠ «rabban-gamliel» ↔ p = «rabbi-yehoshua-b-hananyah»)) := by
  refine ⟨by decide, ?_⟩
  rintro (rfl|rfl) <;> decide

theorem consequence (possible : Person → Prop) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 0).take 8 = ["אמר", "רב", "יהודה", "אמר", "שמואל", "אין", "הלכה", "כר\"ג"] ∧
     (words.drop 20).take 8 = ["אמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כר'", "יהושע"]) ∧
    ((∀ p, possible p → (p ≠ «rabban-gamliel» ↔ p = «rabbi-yehoshua-b-hananyah»)) ↔ (∀ p, possible p → resolves p)) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h p hp; by_cases a : p = «rabban-gamliel»
    · exact Or.inl a
    · exact Or.inr ((h p hp).1 a)
  · intro h p hp; rcases h p hp with rfl | rfl <;> decide

end Talmud.ShmuelAndTheTwoReportsAboutPreparation
