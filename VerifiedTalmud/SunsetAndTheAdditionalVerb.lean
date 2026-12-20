import VerifiedTalmud.Catalog
/-! 56a:14. Distinguish a longer eating interval from Rav Yitzḥak bar Avudimi’s sunset cutoff. Assume the eating interval extends beyond sunset. The intervals can disagree even if application follows slaughter. Use the reply on the next page to take sunset as an exclusive endpoint for the blood. For an application at or after slaughter the threshold is reached exactly at sunset. -/
namespace Talmud.SunsetAndTheAdditionalVerb
open Catalog

def words : List String := ["האי", "מיבעי", "ליה"]
def context56ap13 : List String := ["אמר", "רב", "יצחק", "בר", "אבודימי", "מנין", "לדם", "שנפסל", "בשקיעת", "החמה", "שנאמר", "(ויקרא", "ז,", "טז)", "ביום", "הקריבו", "את", "זבחו", "יאכל", "ביום", "שאתה", "זובח", "אתה", "מקריב", "ביום", "שאי", "אתה", "זובח", "אי", "אתה", "מקריב"]
def context56bp1 : List String := ["לגופיה", "אם", "כן", "נימא", "קרא", "ביום", "זבחו", "יאכל", "הקריבו", "למה", "לי", "ש\"מ", "ביום", "שאתה", "זובח", "אתה", "מקריב", "ביום", "שאי", "אתה", "זובח", "אי", "אתה", "מקריב"]


def sameDay (slaughter application dusk : Nat) := slaughter ≤ application ∧ application < dusk

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-avudimi» then decide ((context56ap13.drop 1).take 4 = ["רב", "יצחק", "בר", "אבודימי"]) else
  false

theorem originalUse (kill dusk limit : Nat) :
    (inPassage «rav-yitzhak-b-avudimi» = true ∧
     (context56ap13.drop 6).take 4 = ["לדם", "שנפסל", "בשקיעת", "החמה"] ∧
     (words.drop 0).take 3 = ["האי", "מיבעי", "ליה"]) ∧
    (kill < dusk → dusk < limit → (kill ≤ dusk ∧ dusk < limit) ∧ ¬sameDay kill dusk dusk) := by
  refine ⟨by decide, ?_⟩
  unfold sameDay
  omega

theorem sunsetBoundary (kill t dusk : Nat) :
    (inPassage «rav-yitzhak-b-avudimi» = true ∧
     (context56bp1.drop 8).take 3 = ["הקריבו", "למה", "לי"] ∧
     (context56bp1.drop 12).take 5 = ["ביום", "שאתה", "זובח", "אתה", "מקריב"] ∧
     (words.drop 0).take 3 = ["האי", "מיבעי", "ליה"]) ∧
    (kill ≤ t → (¬sameDay kill t dusk ↔ dusk ≤ t)) := by
  refine ⟨by decide, ?_⟩
  unfold sameDay
  omega

end Talmud.SunsetAndTheAdditionalVerb
