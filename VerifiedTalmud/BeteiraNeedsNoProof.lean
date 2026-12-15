import VerifiedTalmud.Catalog
/-! 65b:13. Rabbi Yehuda ben Beteira (left unnamed: the catalog has two identical entries). The first flag marks his view. He says the proof is unnecessary; only without his view, and with no other derivation, would it be needed. -/
namespace Talmud.BeteiraNeedsNoProof
open Catalog

def words : List String := ["רבי", "יהודה", "בן", "בתירא", "אומר", "אינו", "צריך"]

abbrev proofNeeded (beteiraView derivedElsewhere : Bool) : Bool := !beteiraView && !derivedElsewhere

theorem textualCase (d : Bool) :
    ((words.drop 0).take 5 = ["רבי", "יהודה", "בן", "בתירא", "אומר"]) ∧
    (proofNeeded true d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (b : Bool) :
    ((words.drop 5).take 2 = ["אינו", "צריך"]) ∧
    (proofNeeded false false = true ∧ proofNeeded b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BeteiraNeedsNoProof
