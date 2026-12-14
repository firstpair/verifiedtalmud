import VerifiedTalmud.Catalog
/-! 69b:12–13. The flags mark killing it and the world’s procreation depending on it. With both, the world would end; no fresh egg was found in all the Land in three days. Great, mighty and awesome, one each; Rav Giddel instead reads “great” as pronouncing the explicit name. -/
namespace Talmud.GreatMightyAndAwesomeRestored
open Catalog

def paragraph12 : List String := ["אמר", "להו", "חזו", "דאי", "קטליתו", "ליה", "לההוא", "כליא", "עלמא", "חבשוהו", "תלתא", "יומי", "ובעו", "ביעתא", "בת", "יומא", "בכל", "ארץ", "ישראל", "ולא", "אשתכח", "אמרי", "היכי", "נעביד", "נקטליה", "כליא", "עלמא", "ניבעי", "רחמי", "אפלגא", "פלגא", "ברקיעא", "לא", "יהבי", "כחלינהו", "לעיניה", "ושבקוהו", "ואהני", "דלא", "מיגרי", "ביה", "לאיניש", "בקריבתה"]
def paragraph13 : List String := ["במערבא", "מתנו", "הכי", "רב", "גידל", "אמר", "גדול", "שגדלו", "בשם", "המפורש", "ורב", "מתנא", "אמר", "(נחמיה", "ט,", "לב)", "האל", "הגדול", "הגבור", "והנורא"]

def words : List String := paragraph12 ++ paragraph13
abbrev worldEnds (inclinationKilled reproductionNeedsIt : Bool) : Bool := inclinationKilled && reproductionNeedsIt
abbrev appellations (great mighty awesome : Nat) : Nat := great + mighty + awesome

def inPassage (p : Person) : Bool :=
  if p = «rav-giddel» then decide ((words.drop 46).take 3 = ["רב", "גידל", "אמר"]) else
  if p = «rav-matenah» then decide ((words.drop 53).take 3 = ["ורב", "מתנא", "אמר"]) else
  false

theorem textualCase (k r : Bool) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav-matenah» = true ∧
     (words.drop 3).take 6 = ["דאי", "קטליתו", "ליה", "לההוא", "כליא", "עלמא"]) ∧
    (worldEnds k r = true ↔ k = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases r <;> decide

theorem consequence (a b c : Nat) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav-matenah» = true ∧
     (words.drop 59).take 4 = ["האל", "הגדול", "הגבור", "והנורא"]) ∧
    (a = 1 → b = 1 → c = 1 → appellations a b c = 3) := by
  refine ⟨by decide, ?_⟩
  unfold appellations
  omega

end Talmud.GreatMightyAndAwesomeRestored
