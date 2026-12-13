import VerifiedTalmud.Catalog
/-! 7b:10. Rav Ḥisda’s vertical extension differs from a height-limited reading at a hundred cubits exactly when the proposed limit is lower. Landing on the reed is assumed. For each proposed finite ceiling an additional cubit gives a private-domain landing classified differently. -/
namespace Talmud.HisdaAndTheHeightOfTheReed
open Catalog

def words : List String := ["גופא", "אמר", "רב", "חסדא", "נעץ", "קנה", "ברשות", "היחיד", "וזרק", "ונח", "על", "גביו", "אפי'", "גבוה", "מאה", "אמה", "חייב", "מפני", "שרה\"י", "עולה", "עד", "לרקיע", "לימא", "רב", "חסדא", "דאמר", "כרבי", "דתניא", "זרק", "ונח", "ע\"ג", "זיז", "כ\"ש", "ר'", "מחייב", "וחכמים", "פוטרים", "(אלמא", "לא", "בעינן", "מקום", "ד'", "על", "ד')"]

def inside (basePrivate : Bool) (_height : Nat) := basePrivate
def capped (basePrivate : Bool) (height bound : Nat) := basePrivate && decide (height ≤ bound)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 2).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (b : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 13).take 9 = ["גבוה", "מאה", "אמה", "חייב", "מפני", "שרה\"י", "עולה", "עד", "לרקיע"]) ∧
    (inside true 100 ≠ capped true 100 b ↔ b < 100) := by
  refine ⟨by decide, ?_⟩
  simp [inside,capped]

theorem consequence (b : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 17).take 5 = ["מפני", "שרה\"י", "עולה", "עד", "לרקיע"]) ∧
    (∃ h, inside true h ≠ capped true h b) := by
  refine ⟨by decide, ?_⟩
  exact ⟨b+1,by simp [inside,capped]⟩

end Talmud.HisdaAndTheHeightOfTheReed
