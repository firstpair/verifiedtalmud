import VerifiedTalmud.Catalog
/-! 19b:1–2. For a proposed second derivation, test sacred status on the teaching or receiving side. The firstborn is sacred and the tithe here is ordinary. Remove the supposed prior derivation. In this mixed case only the source test could have raised the objection. -/
namespace Talmud.OneSubjectBeforeTheTitheAnalogy
open Catalog

def paragraph1 : List String := ["הניחא", "למאן", "דאמר", "בתר", "למד", "אזלינן", "אלא", "למאן", "דאמר", "בתר", "מלמד", "אזלינן", "מאי", "איכא", "למימר"]
def paragraph2 : List String := ["דם", "ובשר", "חדא", "מילתא", "היא:"]

def words : List String := paragraph1 ++ paragraph2
abbrev blocked2007 (source target followSource prior : Bool) := prior && (if followSource then source else target)

theorem textualCase (s t p : Bool) :
    ((words.drop 3).take 3 = ["בתר", "למד", "אזלינן"] ∧
     (words.drop 9).take 3 = ["בתר", "מלמד", "אזלינן"]) ∧
    (blocked2007 s t true p ≠ blocked2007 s t false p ↔ p = true ∧ s ≠ t) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> cases p <;> decide

theorem consequence (f : Bool) :
    ((words.drop 15).take 5 = ["דם", "ובשר", "חדא", "מילתא", "היא:"]) ∧
    ((blocked2007 true false f true && !blocked2007 true false f false) = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.OneSubjectBeforeTheTitheAnalogy
