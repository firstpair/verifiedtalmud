import VerifiedTalmud.Catalog
/-! 27b:4. Each possible source of foreign dust independently defeats eligibility under these tests. The additional exclusion for one who was killed operates even with all three burial objections removed. -/
namespace Talmud.DustAndBurialSurfaces
open Catalog

def words : List String := ["ואיזהו", "מת", "שאין", "לו", "רקב", "נקבר", "בכסותו", "או", "בארון", "של", "עץ", "או", "ע\"ג", "רצפה", "של", "לבנים", "זהו", "מת", "שאין", "לו", "רקב", "ולא", "אמרו", "רקב", "אלא", "למת", "בלבד", "למעוטי", "הרוג", "דלא"]

abbrev eligible188 (cloth wood brick killed : Bool) := !(cloth || wood || brick || killed)

theorem textualCase (c w b k : Bool) :
    ((words.drop 5).take 11 = ["נקבר", "בכסותו", "או", "בארון", "של", "עץ", "או", "ע\"ג", "רצפה", "של", "לבנים"]) ∧
    (eligible188 c w b k = true → c = false ∧ w = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases w <;> cases b <;> cases k <;> decide

theorem consequence (k : Bool) :
    ((words.drop 27).take 2 = ["למעוטי", "הרוג"]) ∧
    (eligible188 false false false k = true ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.DustAndBurialSurfaces
