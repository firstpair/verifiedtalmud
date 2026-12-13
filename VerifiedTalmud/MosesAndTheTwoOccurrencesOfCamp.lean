import VerifiedTalmud.Catalog
/-! 110a:5. Compare the consonants of the final words of the Psalm and Exodus quotations. The two terms differ in their initial preposition but share the full remaining word for camp. Anchor the four forms of Moses’s name independently. The last two fall strictly between the first and second camp references, with the second camp reference closing the passage. -/
namespace Talmud.MosesAndTheTwoOccurrencesOfCamp
open Catalog

def words : List String := ["(במדבר", "טז,", "ד)", "וישמע", "משה", "ויפול", "על", "פניו", "מה", "שמועה", "שמע", "אמר", "רבי", "שמואל", "בר", "נחמני", "א\"ר", "יונתן", "שחשדוהו", "מאשת", "איש", "שנאמר", "(תהלים", "קו,", "טז)", "ויקנאו", "למשה", "במחנה", "א\"ר", "שמואל", "בר", "יצחק", "מלמד", "שכל", "אחד", "ואחד", "קנא", "את", "אשתו", "ממשה", "שנאמר", "(שמות", "לג,", "ז)", "ומשה", "יקח", "את", "האהל", "ונטה", "לו", "מחוץ", "למחנה"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def inner := 27
def outer := 51

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 4).take 1 = ["משה"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 12).take 4 = ["רבי", "שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 17).take 1 = ["יונתן"]) else
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 29).take 3 = ["שמואל", "בר", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «moses» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 25).take 3 = ["ויקנאו", "למשה", "במחנה"] ∧
     (words.drop 44).take 8 = ["ומשה", "יקח", "את", "האהל", "ונטה", "לו", "מחוץ", "למחנה"]) ∧
    (let a := letters (words[inner]?.getD ""); let b := letters (words[outer]?.getD ""); a.head? ≠ b.head? ∧ a.tail = b.tail ∧ a.tail.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «moses» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 3).take 5 = ["וישמע", "משה", "ויפול", "על", "פניו"] ∧
     (words.drop 25).take 3 = ["ויקנאו", "למשה", "במחנה"] ∧
     (words.drop 36).take 4 = ["קנא", "את", "אשתו", "ממשה"] ∧
     (words.drop 44).take 4 = ["ומשה", "יקח", "את", "האהל"]) ∧
    (let refs := [4, 26, 39, 44]; refs.Pairwise (· < ·) ∧ (refs.filter fun i => decide (inner < i ∧ i < outer)).length = 2 ∧ outer+1 = words.length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MosesAndTheTwoOccurrencesOfCamp
