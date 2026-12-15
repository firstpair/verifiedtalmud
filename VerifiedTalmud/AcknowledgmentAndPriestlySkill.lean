import VerifiedTalmud.Catalog
/-! 133a:1–2. Hold the other qualifications for a share fixed. The baraita treats denial as independently disqualifying. Compare the inferred test of acknowledgment with a stricter test that additionally requires proficiency. -/
namespace Talmud.AcknowledgmentAndPriestlySkill
open Catalog

def paragraph1 : List String := ["וקבלות", "הזאות", "והשקאת", "סוטה", "ועריפת", "עגלה", "ערופה", "וטהרת", "מצורע", "ונשיאות", "כפים", "בין", "מבפנים", "בין", "מבחוץ", "תלמוד", "לומר", "מבני", "אהרן", "עבודה", "האמורה", "לבני", "אהרן"]
def paragraph2 : List String := ["וכל", "כהן", "שאינו", "מודה", "בה", "אין", "לו", "חלק", "בכהונה", "טעמא", "דאינו", "מודה", "בה", "הא", "מודה", "בה", "אע\"ג", "דאינו", "בקי", "בהן"]

def words : List String := paragraph1 ++ paragraph2
abbrev excluded (acknowledges _skilled : Bool) := !acknowledges

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 18).take 1 = ["אהרן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «aaron» = true ∧
     (words.drop 19).take 4 = ["עבודה", "האמורה", "לבני", "אהרן"] ∧
     (words.drop 23).take 9 = ["וכל", "כהן", "שאינו", "מודה", "בה", "אין", "לו", "חלק", "בכהונה"]) ∧
    (excluded false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a s : Bool) :
    (inPassage «aaron» = true ∧
     (words.drop 32).take 11 = ["טעמא", "דאינו", "מודה", "בה", "הא", "מודה", "בה", "אע\"ג", "דאינו", "בקי", "בהן"]) ∧
    (excluded a s ≠ (!(a && s)) ↔ a = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

end Talmud.AcknowledgmentAndPriestlySkill
