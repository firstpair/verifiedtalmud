import VerifiedTalmud.Catalog
/-! 72b:7–8. Code the reading “crown” as one and the reading “stranger” as zero. The model follows only the stated dependence on merit. The first verse addresses one person and the second uses a plural verb. Take the plural to mean at least two. -/
namespace Talmud.CrownOrStranger
open Catalog

def paragraph7 : List String := ["רבי", "יוחנן", "רמי", "כתיב", "זר", "וקרינן", "זיר", "זכה", "נעשית", "לו", "זיר", "לא", "זכה", "זרה", "הימנו"]
def paragraph8 : List String := ["ר'", "יוחנן", "רמי", "כתיב", "(דברים", "י,", "א)", "ועשית", "לך", "ארון", "עץ", "וכתיב", "(שמות", "כה,", "י)", "ועשו", "ארון", "עצי", "שטים", "מכאן", "לתלמיד", "חכם", "שבני", "עירו", "מצווין", "לעשות", "לו", "מלאכתו"]

def words : List String := paragraph7 ++ paragraph8
abbrev reading (merit : Bool) : Nat := if merit then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 8 = ["זכה", "נעשית", "לו", "זיר", "לא", "זכה", "זרה", "הימנו"]) ∧
    (reading a = reading b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (s p : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 22).take 4 = ["ועשית", "לך", "ארון", "עץ"] ∧
     (words.drop 30).take 4 = ["ועשו", "ארון", "עצי", "שטים"]) ∧
    (s = 1 → 2 ≤ p → s < p) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.CrownOrStranger
