import VerifiedTalmud.Catalog
/-! 8b:8–10. The first flag records that the material was set aside for a doubtful need; the second that it is now used for a definite obligation. Stove ashes are intended only for definite cases. Earth brought for an infant’s excrement, a doubtful need, may cover a bird’s blood; earth brought for the bird may not cover excrement. The Sages of Neharbela, who permit both, are not modeled. -/
namespace Talmud.AshesPreparedForCertainCovering
open Catalog

def paragraph8 : List String := ["אלא", "אמר", "רבא", "אפר", "כירה", "דעתו", "לודאי", "ואין", "דעתו", "לספק"]
def paragraph9 : List String := ["ואזדא", "רבא", "לטעמיה", "דאמר", "רבא", "הכניס", "עפר", "לכסות", "בו", "צואה", "מותר", "לכסות", "בו", "דם", "צפור", "דם", "צפור", "אסור", "לכסות", "בו", "צואה"]
def paragraph10 : List String := ["נהרבלאי", "אמרי", "אפילו", "הכניס", "עפר", "לכסות", "בו", "דם", "צפור", "מותר", "לכסות", "בו", "צואה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev mayCoverWith (preparedForDoubtful usedForCertain : Bool) := preparedForDoubtful || usedForCertain

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 5 = ["אלא", "אמר", "רבא", "אפר", "כירה"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 3).take 7 = ["אפר", "כירה", "דעתו", "לודאי", "ואין", "דעתו", "לספק"]) ∧
    (mayCoverWith false u = true ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (u : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 25).take 6 = ["דם", "צפור", "אסור", "לכסות", "בו", "צואה"]) ∧
    (mayCoverWith true u = true ∧ mayCoverWith false false = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.AshesPreparedForCertainCovering
