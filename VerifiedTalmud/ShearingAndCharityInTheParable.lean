import VerifiedTalmud.Catalog
/-! 7a:21. Use a common carrying capacity and base load. Add a wet fleece load only to the unshorn sheep, following the explanation of the parable. Interpret removal of a burden as the point of comparison in the school of Rabbi Yishmael. No monetary threshold for charity is inferred. -/
namespace Talmud.ShearingAndCharityInTheParable
open Catalog

def words : List String := ["מאי", "וכן", "נגוזו", "ועבר", "תנא", "דבי", "ר'", "ישמעאל", "כל", "הגוזז", "מנכסיו", "ועושה", "מהן", "צדקה", "ניצל", "מדינה", "של", "גיהנם", "משל", "לשתי", "רחילות", "שהיו", "עוברות", "במים", "אחת", "גזוזה", "ואחת", "אינה", "גזוזה", "גזוזה", "עברה", "ושאינה", "גזוזה", "לא", "עברה"]

abbrev crosses (capacity base fleece : Nat) := base + fleece ≤ capacity

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 6).take 2 = ["ר'", "ישמעאל"]) else
  false

theorem textualCase (c b w : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 24).take 11 = ["אחת", "גזוזה", "ואחת", "אינה", "גזוזה", "גזוזה", "עברה", "ושאינה", "גזוזה", "לא", "עברה"]) ∧
    ((crosses c b 0 ∧ ¬ crosses c b w) ↔ b ≤ c ∧ c < b+w) := by
  refine ⟨by decide, ?_⟩
  unfold crosses; omega

theorem consequence (c b w : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 8).take 6 = ["כל", "הגוזז", "מנכסיו", "ועושה", "מהן", "צדקה"] ∧
     (words.drop 29).take 6 = ["גזוזה", "עברה", "ושאינה", "גזוזה", "לא", "עברה"]) ∧
    (crosses c b 0 → ¬ crosses c b w → 0 < w) := by
  refine ⟨by decide, ?_⟩
  unfold crosses; omega

end Talmud.ShearingAndCharityInTheParable
