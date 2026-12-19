import VerifiedTalmud.Catalog
/-! 33b:26. The Mishnah cites a doubled word of thanks. The model tests the opening two words of this utterance. For a second word followed by any continuation, the test requires a second identical token. -/
namespace Talmud.RepeatedThanksSilenced
open Catalog

def words : List String := ["מודים", "מודים", "משתקין", "אותו:"]

def doublesThanks (xs : List String) := decide (xs.take 2 = ["מודים", "מודים"])

theorem textualCase  :
    ((words.drop 0).take 4 = ["מודים", "מודים", "משתקין", "אותו:"]) ∧
    (doublesThanks words = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : String) (tail : List String) :
    ((words.drop 0).take 2 = ["מודים", "מודים"]) ∧
    (doublesThanks ["מודים"] = false ∧ (doublesThanks ("מודים" :: w :: tail) = true ↔ w = "מודים")) := by
  refine ⟨by decide, ?_⟩
  simp [doublesThanks]

end Talmud.RepeatedThanksSilenced
