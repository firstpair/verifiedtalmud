import VerifiedTalmud.Catalog
/-! 6b:2. Rabbi Shimon distinguishes the two maternal origins in the passage. If the two occurrences each supply one case, they cover both possible origins precisely when they are assigned different cases. Once one occurrence is assigned a case, exactly one assignment of the second covers both. This models the division in Rabbi Shimon’s reading without treating the verses as interchangeable in every respect. -/
namespace Talmud.ShimonAndTheTwoCamelReadings
open Catalog

def words : List String := ["רבי", "שמעון", "אומר", "גמל", "(ויקרא", "יא", "ד)", "גמל", "(דברים", "יד", "ז)", "שני", "פעמים", "אחד", "גמל", "הנולד", "מן", "הגמלה", "ואחד", "גמל", "הנולד", "מן", "הפרה"]

def covers (a b : Bool) := ∀ mother : Bool, a = mother ∨ b = mother

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 11).take 2 = ["שני", "פעמים"] ∧
     (words.drop 13).take 5 = ["אחד", "גמל", "הנולד", "מן", "הגמלה"] ∧
     (words.drop 18).take 5 = ["ואחד", "גמל", "הנולד", "מן", "הפרה"]) ∧
    (covers a b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  unfold covers; cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 8 = ["גמל", "(ויקרא", "יא", "ד)", "גמל", "(דברים", "יד", "ז)"] ∧
     (words.drop 11).take 2 = ["שני", "פעמים"]) ∧
    (covers a b ↔ b = !a) := by
  refine ⟨by decide, ?_⟩
  unfold covers; cases a <;> cases b <;> decide

end Talmud.ShimonAndTheTwoCamelReadings
