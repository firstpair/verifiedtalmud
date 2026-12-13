import VerifiedTalmud.Catalog
import VerifiedTalmud.GiftAfterDeath
/-! 135b:6. Bava Batra prefixes eleven words of objection to the twenty-three-word reply in the parallel passage. The formula occurs in both the question and the answer. The two occurrences of “death” in Abaye’s reply are six words apart. Applying the offset to the earlier result puts the first in the explanation of acquisition and the second in the wording of the gift. -/
namespace Talmud.GiftClauseAcrossTractates
open Catalog

def words : List String := ["אלא", "מהיום", "ולאחר", "מיתה", "הוא", "דהויא", "מתנה", "מעכשיו", "לא", "הויא", "מתנה", "אמר", "אביי", "הכי", "קאמר", "איזו", "היא", "מתנת", "בריא", "שהיא", "כמתנת", "שכיב", "מרע", "דלא", "קני", "אלא", "לאחר", "מיתה", "כל", "שכתוב", "בה", "מהיום", "ולאחר", "מיתה"]

def reply := words.drop 11
def phrase := ["מהיום", "ולאחר", "מיתה"]

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 12).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 7 = ["אלא", "מהיום", "ולאחר", "מיתה", "הוא", "דהויא", "מתנה"] ∧
     (words.drop 11).take 4 = ["אמר", "אביי", "הכי", "קאמר"]) ∧
    (reply = GiftAfterDeath.words ∧ reply.length = 23 ∧ (words.drop 1).take 3 = phrase ∧ (words.drop 31).take 3 = phrase) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 23).take 5 = ["דלא", "קני", "אלא", "לאחר", "מיתה"] ∧
     (words.drop 28).take 6 = ["כל", "שכתוב", "בה", "מהיום", "ולאחר", "מיתה"]) ∧
    (reply = GiftAfterDeath.words ∧ (GiftAfterDeath.atWords ["מיתה"]).map (· + 11) = [27,33] ∧ words[27]? = words[33]?) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_, by decide⟩
  rw [GiftAfterDeath.date.2.2]
  rfl

end Talmud.GiftClauseAcrossTractates
