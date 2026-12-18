import VerifiedTalmud.Catalog
/-! 5b:3. The suggested analogy makes the cover as thick as the proposed measure of the cherub’s face. The suggestion presumes a face smaller than one handbreadth. The tradition in 5b:4 supplies the lower bound on the face. A shared measure alone does not supply that bound. -/
namespace Talmud.TheSmallerFaceAsAnObjection
open Catalog

def words : List String := ["ונילף", "מכרוב", "דכתיב", "(שמות", "כה,", "כ)", "אל", "הכפורת", "יהיו", "פני", "הכרובים"]

abbrev challenge1741 (u face cover : Nat) := face < u ∧ face = cover

theorem textualCase (u f c : Nat) :
    ((words.drop 0).take 2 = ["ונילף", "מכרוב"] ∧
     (words.drop 6).take 5 = ["אל", "הכפורת", "יהיו", "פני", "הכרובים"]) ∧
    (challenge1741 u f c → c < u) := by
  refine ⟨by decide, ?_⟩
  unfold challenge1741
  omega

theorem consequence (u f : Nat) :
    ((words.drop 0).take 2 = ["ונילף", "מכרוב"]) ∧
    ((∃ c, challenge1741 u f c) ↔ ¬ u ≤ f) := by
  refine ⟨by decide, ?_⟩
  simp [challenge1741]

end Talmud.TheSmallerFaceAsAnObjection
