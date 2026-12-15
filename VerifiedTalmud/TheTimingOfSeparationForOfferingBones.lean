import VerifiedTalmud.Catalog
/-! 86a:9–12. Compare the consumable offerings in the objection with its unqualified reading for burnt offerings. Keep Adda bar Ahava’s numbered identity open. Compare liability after sprinkling according to when the bones separated. Lack of liability does not imply permission to benefit. -/
namespace Talmud.TheTimingOfSeparationForOfferingBones
open Catalog

def paragraph9 : List String := ["מתיב", "רב", "אדא", "בר", "אהבה", "עצמות", "קדשים", "לפני", "זריקה", "מועלין", "בהן"]
def paragraph10 : List String := ["לאחר", "זריקה", "אין", "מועלין", "בהן", "ושל", "עולה", "מועלין", "בהן", "לעולם"]
def paragraph11 : List String := ["אימא", "ושל", "עולה", "פירשו", "לפני", "זריקה", "אין", "מועלין", "בהן", "לאחר", "זריקה", "מועלין", "בהן", "לעולם"]
def paragraph12 : List String := ["ופליגא", "דר\"א", "דא\"ר", "אלעזר", "פירשו", "לפני", "זריקה", "מועלין", "בהם", "לאחר", "זריקה", "לא", "נהנין", "ולא", "מועלין:"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev dissent := «rabbi-elazar-b-pedat»
abbrev ordinary (sprinkled : Bool) := !sprinkled
abbrev liability (elazar before : Bool) := elazar == before

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 38).take 1 = ["אלעזר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 5).take 6 = ["עצמות", "קדשים", "לפני", "זריקה", "מועלין", "בהן"] ∧
     (words.drop 11).take 10 = ["לאחר", "זריקה", "אין", "מועלין", "בהן", "ושל", "עולה", "מועלין", "בהן", "לעולם"]) ∧
    (ordinary s ≠ true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 24).take 6 = ["פירשו", "לפני", "זריקה", "אין", "מועלין", "בהן"] ∧
     (words.drop 38).take 12 = ["אלעזר", "פירשו", "לפני", "זריקה", "מועלין", "בהם", "לאחר", "זריקה", "לא", "נהנין", "ולא", "מועלין:"]) ∧
    (dissent = «rabbi-elazar-b-pedat» ∧ liability true b ≠ liability false b ∧ liability true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TheTimingOfSeparationForOfferingBones
