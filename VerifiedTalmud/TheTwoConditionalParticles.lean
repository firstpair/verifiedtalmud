import VerifiedTalmud.Catalog
/-! 15b:3–5. Model the two derivations for offspring and substitutes. Blemished describes the source animal. The two occurrences of if play independent roles. Inclusion here leaves the separate post-redemption question open. -/
namespace Talmud.TheTwoConditionalParticles
open Catalog

def paragraph3 : List String := ["מנא", "הני", "מילי", "דתנו", "רבנן", "זכר", "לרבות", "את", "הולד", "ונקבה", "לרבות", "את", "התמורה"]
def paragraph4 : List String := ["ואין", "לי", "אלא", "ולד", "תמימין", "ותמורת", "תמימים", "ולדי", "בעלי", "מומין", "ותמורת", "בעלי", "מומין", "מנין", "כשהוא", "אומר", "אם", "זכר", "לרבות", "ולד", "בעלי", "מומין", "אם", "נקבה", "לרבות", "תמורת", "בעלי", "מומין"]
def paragraph5 : List String := ["אותן", "ולדות", "שלאחר", "פדיונן", "מה", "תהא", "עליהן", "לפני", "פדיונן", "מיפלג", "פליגי", "בהו", "איכא", "למאן", "דאמר", "קדשי", "ליקרב", "ואיכא", "למאן", "דאמר", "קדשי", "לרעייה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev covered (blemished substitute maleIf femaleIf : Bool) := !blemished || (if substitute then femaleIf else maleIf)

theorem textualCase (b s : Bool) :
    ((words.drop 5).take 8 = ["זכר", "לרבות", "את", "הולד", "ונקבה", "לרבות", "את", "התמורה"] ∧
     (words.drop 13).take 7 = ["ואין", "לי", "אלא", "ולד", "תמימין", "ותמורת", "תמימים"]) ∧
    (covered b s false false = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

theorem consequence (m f : Bool) :
    ((words.drop 29).take 12 = ["אם", "זכר", "לרבות", "ולד", "בעלי", "מומין", "אם", "נקבה", "לרבות", "תמורת", "בעלי", "מומין"]) ∧
    ((covered true false m f && covered true true m f) = (m && f)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases f <;> decide

end Talmud.TheTwoConditionalParticles
