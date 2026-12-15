import VerifiedTalmud.Catalog
/-! 24a:1. Index the practices in the question by natural numbers. Compare some observance with none. Formalize this reply in isolation, without extending it beyond the practices under discussion. -/
namespace Talmud.ShmuelsAnswerAboutMourningOnShabbat
open Catalog

def words : List String := ["בעא", "מיניה", "ר'", "יוחנן", "משמואל", "יש", "אבילות", "בשבת", "או", "אין", "אבילות", "בשבת", "אמר", "ליה", "אין", "אבילות", "בשבת"]

abbrev someMourning (observed : Nat → Prop) := ∃ practice, observed practice

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 2 = ["ר'", "יוחנן"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["משמואל"]) else
  false

theorem textualCase (obs : Nat → Prop) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 12 = ["בעא", "מיניה", "ר'", "יוחנן", "משמואל", "יש", "אבילות", "בשבת", "או", "אין", "אבילות", "בשבת"]) ∧
    (someMourning obs ∨ ∀ p, ¬ obs p) := by
  refine ⟨by decide, ?_⟩
  by_cases h : someMourning obs
  · exact Or.inl h
  · exact Or.inr (fun p hp => h ⟨p, hp⟩)

theorem consequence (obs : Nat → Prop) (p : Nat) (reply : ¬ someMourning obs) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 12).take 5 = ["אמר", "ליה", "אין", "אבילות", "בשבת"]) ∧
    (¬ obs p) := by
  refine ⟨by decide, ?_⟩
  exact fun hp => reply ⟨p, hp⟩

end Talmud.ShmuelsAnswerAboutMourningOnShabbat
