import VerifiedTalmud.Catalog
/-! 10b:4–5. Rabba: he designated both black and white birds and found them in each other’s places. Though both colors were designated, the swapped birds are forbidden: they may be others. The flags mark designation and a swap. Rabbi Ḥanina: where majority and proximity conflict, follow the majority. The flags mark the majority and proximity; the ruling follows the majority alone. -/
namespace Talmud.FledglingsFoundInSwappedPlaces
open Catalog

def paragraph4 : List String := ["גמ׳", "פשיטא", "אמר", "רבה", "הכא", "במאי", "עסקינן", "כגון", "שזמן", "שחורים", "ולבנים", "והשכים", "ומצא", "שחורים", "במקום", "לבנים", "ולבנים", "במקום", "שחורים", "מהו", "דתימא", "הני", "אינהו", "נינהו", "ואתהפוכי", "אתהפוך", "קמ\"ל", "הנך", "אזדו", "לעלמא", "והני", "אחריני", "נינהו"]
def paragraph5 : List String := ["לימא", "מסייע", "ליה", "לר'", "חנינא", "דאמר", "ר'", "חנינא", "רוב", "וקרוב", "הלך", "אחר", "הרוב"]

def words : List String := paragraph4 ++ paragraph5
abbrev permitted (designated swapped : Bool) := designated && !swapped
abbrev followMajority (majority near : Bool) := majority || (near && majority)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 2).take 2 = ["אמר", "רבה"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 38).take 3 = ["דאמר", "ר'", "חנינא"]) else
  false

theorem textualCase (d s : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 7).take 4 = ["כגון", "שזמן", "שחורים", "ולבנים"]) ∧
    (permitted d s = true ↔ d = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases s <;> decide

theorem consequence (m n : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 41).take 5 = ["רוב", "וקרוב", "הלך", "אחר", "הרוב"]) ∧
    (followMajority m n = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases n <;> decide

end Talmud.FledglingsFoundInSwappedPlaces
