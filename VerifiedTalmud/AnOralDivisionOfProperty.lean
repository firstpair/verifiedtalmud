import VerifiedTalmud.Catalog
/-! 14b:17. Read the unqualified Elazar of this cited mishna as the tanna ben Shamua. Distinguish land from movables. Use the deathbed limitation supplied by the aligned explanation. The ordinary methods remain available in the model. -/
namespace Talmud.AnOralDivisionOfProperty
open Catalog

def words : List String := ["דתנן", "המחלק", "נכסיו", "על", "פיו", "ר'", "אלעזר", "אומר", "אחד", "בריא", "ואחד", "מסוכן", "נכסים", "שיש", "להן", "אחריות", "נקנין", "בכסף", "ובשטר", "ובחזקה", "ושאין", "להן", "אחריות", "אין", "נקנין", "אלא", "במשיכה", "וחכמים", "אומרים", "אלו", "ואלו", "נקנין", "באמירה"]

inductive Method where | money | deed | possession | pulling | speech deriving DecidableEq
abbrev ordinary (land : Bool) := if land then [Method.money, .deed, .possession] else [.pulling]
abbrev methods (sages dying land : Bool) := if sages && dying then Method.speech :: ordinary land else ordinary land

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 6).take 1 = ["אלעזר"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 8).take 4 = ["אחד", "בריא", "ואחד", "מסוכן"] ∧
     (words.drop 16).take 4 = ["נקנין", "בכסף", "ובשטר", "ובחזקה"] ∧
     (words.drop 23).take 4 = ["אין", "נקנין", "אלא", "במשיכה"]) ∧
    (methods false d true = [.money,.deed,.possession] ∧ methods false d false = [.pulling]) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (s d l : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 27).take 6 = ["וחכמים", "אומרים", "אלו", "ואלו", "נקנין", "באמירה"]) ∧
    (Method.speech ∈ methods s d l ↔ s = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> cases l <;> decide

end Talmud.AnOralDivisionOfProperty
