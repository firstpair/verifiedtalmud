import VerifiedTalmud.Catalog
/-! 72a:4–5. He repeated the answer forty times until it was as if in his purse. The flags mark one who uprooted the purpose and one who erred. On Rabbi Eliezer’s reasoning there is no difference: either is liable. -/
namespace Talmud.FortyRepetitionsInTheCrowd
open Catalog

def paragraph4 : List String := ["אשכחיה", "רב", "יצחק", "בר", "יוסף", "לר'", "אבהו", "דהוה", "קאי", "באוכלוסא", "דאינשי", "א\"ל", "מתניתין", "מאי", "א\"ל", "רישא", "בעוקר", "וסיפא", "בטועה", "תנא", "מיניה", "ארבעין", "זימנין", "ודמי", "ליה", "כמאן", "דמנחא", "בכיסיה"]
def paragraph5 : List String := ["תנן", "א\"ר", "אליעזר", "מה", "אם", "פסח", "שמותר", "לשמו", "כששינה", "את", "שמו", "חייב", "זבחים", "שהן", "אסורין", "לשמן", "כששינה", "את", "שמן", "אינו", "דין", "שיהא", "חייב", "ואם", "איתא", "הא", "לא", "דמי", "דרישא", "בעוקר", "וסיפא", "בטועה"]

def words : List String := paragraph4 ++ paragraph5
abbrev learnedTimes (times : Nat) (fromAbbahu : Bool) : Nat := if fromAbbahu then times else 0
abbrev liable (uprooted erred : Bool) : Bool := uprooted || erred

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-yosef» then decide ((words.drop 1).take 4 = ["רב", "יצחק", "בר", "יוסף"]) else
  if p = «rabbi-abahu» then decide ((words.drop 6).take 1 = ["אבהו"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 30).take 1 = ["אליעזר"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 19).take 4 = ["תנא", "מיניה", "ארבעין", "זימנין"]) ∧
    (n = 40 → learnedTimes n true = 40 ∧ learnedTimes n false = 0) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  exact ⟨rfl, rfl⟩

theorem consequence (u e : Bool) :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 31).take 9 = ["מה", "אם", "פסח", "שמותר", "לשמו", "כששינה", "את", "שמו", "חייב"]) ∧
    (liable u e = true ↔ u = true ∨ e = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases e <;> decide

end Talmud.FortyRepetitionsInTheCrowd
