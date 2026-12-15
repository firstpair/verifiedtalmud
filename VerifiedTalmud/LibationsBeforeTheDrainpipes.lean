import VerifiedTalmud.Catalog
/-! 11b:11. The first flag marks consecrated libations, the second that they have descended to the drainpipes of the altar. From the moment of consecration one is liable for misuse, until they reach the drainpipes. The flags are as before. The Gemara asks whether the mishna disagrees with Rabbi Elazar son of Rabbi Tzadok, who holds that the drainpipes were sealed; once the wine reaches them, no misuse applies. -/
namespace Talmud.LibationsBeforeTheDrainpipes
open Catalog

def words : List String := ["נסכים", "בתחילה", "מועלין", "בהן", "[וכו']", "לימא", "מתני'", "דלא", "כר\"א", "בר", "רבי", "צדוק"]

abbrev subjectToMisuse (consecrated reachedDrain : Bool) : Bool := consecrated && !reachedDrain

theorem textualCase (d : Bool) :
    ((words.drop 0).take 4 = ["נסכים", "בתחילה", "מועלין", "בהן"]) ∧
    (subjectToMisuse true d = !d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (c : Bool) :
    ((words.drop 9).take 3 = ["בר", "רבי", "צדוק"]) ∧
    (subjectToMisuse c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.LibationsBeforeTheDrainpipes
