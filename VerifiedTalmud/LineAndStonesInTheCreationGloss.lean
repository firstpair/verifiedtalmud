import VerifiedTalmud.Catalog
/-! 12a:7. The exposition identifies tohu with the encompassing line. Read the imagery within the teaching. Bohu is glossed as submerged stones from which water emerges. Restrict the comparison to these two images. -/
namespace Talmud.LineAndStonesInTheCreationGloss
open Catalog

def words : List String := ["תנא", "תהו", "קו", "ירוק", "שמקיף", "את", "כל", "העולם", "כולו", "שממנו", "יצא", "חשך", "שנאמר", "(תהלים", "יח,", "יב)", "ישת", "חשך", "סתרו", "סביבותיו", "בהו", "אלו", "אבנים", "המפולמות", "המשוקעות", "בתהום", "שמהן", "יוצאין", "מים", "שנאמר", "(ישעיהו", "לד,", "יא)", "ונטה", "עליה", "קו", "תהו", "ואבני", "בהו"]

inductive Image where | line | stones deriving DecidableEq
open Image
abbrev darkness (i : Image) := i = line
abbrev water (i : Image) := i = stones

def inPassage (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 30).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase  :
    (inPassage «isaiah» = true ∧
     (words.drop 1).take 11 = ["תהו", "קו", "ירוק", "שמקיף", "את", "כל", "העולם", "כולו", "שממנו", "יצא", "חשך"]) ∧
    (darkness line ∧ ¬ darkness stones) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Image) :
    (inPassage «isaiah» = true ∧
     (words.drop 20).take 9 = ["בהו", "אלו", "אבנים", "המפולמות", "המשוקעות", "בתהום", "שמהן", "יוצאין", "מים"] ∧
     (words.drop 30).take 9 = ["(ישעיהו", "לד,", "יא)", "ונטה", "עליה", "קו", "תהו", "ואבני", "בהו"]) ∧
    (water i ↔ ¬ darkness i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.LineAndStonesInTheCreationGloss
