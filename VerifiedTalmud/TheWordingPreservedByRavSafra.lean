import VerifiedTalmud.Catalog
/-! 47a:5. Rav Safra corrects the wording attributed to Rav at 47a:4. Follow the aligned explanation that both formulations give the same practical timing. Following Rav Safra, use taste as the transmitted verb and eat as the alternative. Compare the two expressions in this report alone. -/
namespace Talmud.TheWordingPreservedByRavSafra
open Catalog

def words : List String := ["למאי", "נפקא", "מינה", "שחייב", "אדם", "לומר", "בלשון", "רבו"]

inductive Verb1563 where | taste | eat deriving DecidableEq
abbrev permission1563 (v : Verb1563) (leaderTasted : Bool) := match v with | .taste => leaderTasted | .eat => leaderTasted
abbrev faithful1563 (v : Verb1563) := v = .taste
def inPassage (p : Person) : Bool := [«rav»,«rav-safra»].contains p

theorem textualCase (t : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-safra» = true ∧
     (words.drop 0).take 3 = ["למאי", "נפקא", "מינה"]) ∧
    (permission1563 .taste t = permission1563 .eat t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (v : Verb1563) :
    (inPassage «rav» = true ∧
     inPassage «rav-safra» = true ∧
     (words.drop 3).take 5 = ["שחייב", "אדם", "לומר", "בלשון", "רבו"]) ∧
    (((∀ t, permission1563 v t = permission1563 .taste t) ∧ ¬ faithful1563 v) ↔ v = .eat) := by
  refine ⟨by decide, ?_⟩
  cases v <;> simp [permission1563, faithful1563]

end Talmud.TheWordingPreservedByRavSafra
