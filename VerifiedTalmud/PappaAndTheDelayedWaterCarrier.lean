import VerifiedTalmud.Catalog
/-! 105b:19. In a timeline where the carrier waits for a reported interval to end and then travels back, the extra delay equals the positive part of the interval remaining on arrival. This models the explanation in the story. Keep readiness and travel time fixed. A return later than the no-wait baseline determines a unique end time, while two different end times before readiness can be indistinguishable. -/
namespace Talmud.PappaAndTheDelayedWaterCarrier
open Catalog

def words : List String := ["ההוא", "בר", "שידא", "דהוה", "בי", "רב", "פפא", "אזל", "לאתויי", "מיא", "מנהרא", "איעכב", "כי", "אתא", "אמרו", "ליה", "אמאי", "איעכבת", "אמר", "להו", "עד", "דחלפי", "מים", "הרעים", "אדהכי"]

def returns (ready clear trip : Nat) := max ready clear + trip

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 5).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (r c t : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 7).take 5 = ["אזל", "לאתויי", "מיא", "מנהרא", "איעכב"] ∧
     (words.drop 16).take 2 = ["אמאי", "איעכבת"] ∧
     (words.drop 20).take 4 = ["עד", "דחלפי", "מים", "הרעים"]) ∧
    (returns r c t - (r+t) = c-r) := by
  refine ⟨by decide, ?_⟩
  unfold returns
  omega

theorem consequence (r c d t : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 12).take 6 = ["כי", "אתא", "אמרו", "ליה", "אמאי", "איעכבת"] ∧
     (words.drop 20).take 4 = ["עד", "דחלפי", "מים", "הרעים"]) ∧
    (returns r c t = returns r d t ↔ c = d ∨ (c ≤ r ∧ d ≤ r)) := by
  refine ⟨by decide, ?_⟩
  unfold returns
  omega

end Talmud.PappaAndTheDelayedWaterCarrier
