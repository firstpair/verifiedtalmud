import VerifiedTalmud.Catalog
import VerifiedTalmud.DailyChorus
/-! 92a:1. The Hebrew at 91b reads Rav Ḥananel citing Rav. The aligned gloss at 92a:1 shortens the name to Rav Ḥanina. The first answer places the ofanim outside the three-word restriction for ministering angels. Keep the third choir’s count from the prior model. The second answer allows a later mention after permission was already granted. Hold the choir fixed and vary prior permission. -/
namespace Talmud.TwoAnswersToTheBlessedVerse
open Catalog

def words : List String := ["ברוך", "אופנים", "הוא", "דאמרי", "ליה", "ואיבעית", "אימא", "כיון", "דאתיהיב", "רשותא", "אתיהיב"]

abbrev allowed1636 (ofanim prior : Bool) (count : Nat) := ofanim = true ∨ prior = true ∨ 3 ≤ count
def inPassage (p : Person) : Bool := [«rav-chananel»,«rav»].contains p

theorem textualCase (a b c : Nat) :
    (inPassage «rav-chananel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 5 = ["ברוך", "אופנים", "הוא", "דאמרי", "ליה"]) ∧
    (Talmud.DailyChorus.chorus «rav» a b c → (allowed1636 true false b ∧ ¬allowed1636 false false b ∧ allowed1636 false false c)) := by
  refine ⟨by decide, ?_⟩
  unfold Talmud.DailyChorus.chorus allowed1636
  grind

theorem consequence (n : Nat) :
    (inPassage «rav-chananel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 5).take 6 = ["ואיבעית", "אימא", "כיון", "דאתיהיב", "רשותא", "אתיהיב"]) ∧
    ((allowed1636 false true n ∧ ¬allowed1636 false false n) ↔ n < 3) := by
  refine ⟨by decide, ?_⟩
  simp [allowed1636]

end Talmud.TwoAnswersToTheBlessedVerse
