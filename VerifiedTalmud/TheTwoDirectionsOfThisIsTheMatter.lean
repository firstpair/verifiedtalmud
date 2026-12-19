import VerifiedTalmud.Catalog
/-! 120b:3. Treat the named addressees as textual labels even where the underlying people overlap. Transfer Aaron, his sons and all Israel from the external-slaughter passage. The heads of the tribes are carried in the opposite direction. The two expanded lists now agree at every label. -/
namespace Talmud.TheTwoDirectionsOfThisIsTheMatter
open Catalog

def words : List String := ["מאי", "ג\"ש", "דתניא", "נאמר", "כאן", "זה", "הדבר", "ונאמר", "להלן", "(ויקרא", "יז,", "ב)", "זה", "הדבר", "מה", "להלן", "אהרן", "ובניו", "וכל", "ישראל", "אף", "כאן", "אהרן", "ובניו", "וכל", "ישראל", "ומה", "כאן", "ראשי", "המטות", "אף", "להלן", "ראשי", "המטות"]

inductive Audience where
  | aaron | sons | israel | heads
  deriving DecidableEq
def vows (a : Audience) := a == .heads
def outside (a : Audience) := a != .heads
def extended (start other : Audience → Bool) (a : Audience) := start a || other a

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 16).take 1 = ["אהרן"]) else
  false

theorem textualCase (a : Audience) :
    (inPassage «aaron» = true ∧
     (words.drop 3).take 6 = ["נאמר", "כאן", "זה", "הדבר", "ונאמר", "להלן"] ∧
     (words.drop 14).take 12 = ["מה", "להלן", "אהרן", "ובניו", "וכל", "ישראל", "אף", "כאן", "אהרן", "ובניו", "וכל", "ישראל"]) ∧
    ((extended vows outside a ≠ vows a) ↔ a = .aaron ∨ a = .sons ∨ a = .israel) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Audience) :
    (inPassage «aaron» = true ∧
     (words.drop 26).take 8 = ["ומה", "כאן", "ראשי", "המטות", "אף", "להלן", "ראשי", "המטות"]) ∧
    (extended outside vows a = extended vows outside a ∧ (extended outside vows a ≠ outside a ↔ a = .heads)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheTwoDirectionsOfThisIsTheMatter
