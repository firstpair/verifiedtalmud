import VerifiedTalmud.Catalog
/-! 62b:7. Date the two local onsets in days on a common scale. Assume summer comes to the valleys first. The vow uses the Galilee where it was made. Count the days from the earlier onset up to but excluding the Galilean one. Simultaneous onsets give zero days. -/
namespace Talmud.ASummerVowInTheGalilee
open Catalog

def words : List String := ["גמ׳", "תניא", "הנודר", "עד", "הקיץ", "בגליל", "וירד", "לעמקים", "אע\"פ", "שהגיע", "הקיץ", "בעמקים", "אסור", "עד", "שיגיע", "הקיץ", "בגליל:"]

def bound (today start : Nat) := today < start

theorem textualCase (low high d : Nat) :
    ((words.drop 2).take 6 = ["הנודר", "עד", "הקיץ", "בגליל", "וירד", "לעמקים"] ∧
     (words.drop 8).take 5 = ["אע\"פ", "שהגיע", "הקיץ", "בעמקים", "אסור"]) ∧
    (low ≤ high → (¬ (bound d high ↔ bound d low) ↔ low ≤ d ∧ d < high)) := by
  refine ⟨by decide, ?_⟩
  unfold bound
  omega

theorem consequence (low high t : Nat) :
    ((words.drop 12).take 5 = ["אסור", "עד", "שיגיע", "הקיץ", "בגליל:"]) ∧
    (low ≤ high → (bound (low+t) high ↔ t < high-low)) := by
  refine ⟨by decide, ?_⟩
  unfold bound
  omega

end Talmud.ASummerVowInTheGalilee
