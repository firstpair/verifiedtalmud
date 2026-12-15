import VerifiedTalmud.Catalog
/-! 96a:9. The initial report is common to both possibilities. A report alone leaves confirmation open. Within the cases already introduced by a report, definite confirmation is decisive. -/
namespace Talmud.SheshetsCertainDeathQualification
open Catalog

def words : List String := ["גמ׳", "אטו", "כולהו", "לאו", "לאחר", "מיתת", "ראשונה", "נינהו", "אמר", "רב", "ששת", "לאחר", "מיתת", "ראשונה", "ודאי:"]

abbrev qualifies (reported confirmed : Bool) := reported && confirmed

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 9).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase  :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 1).take 7 = ["אטו", "כולהו", "לאו", "לאחר", "מיתת", "ראשונה", "נינהו"]) ∧
    (qualifies true false ≠ qualifies true true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 11).take 4 = ["לאחר", "מיתת", "ראשונה", "ודאי:"]) ∧
    (qualifies true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.SheshetsCertainDeathQualification
