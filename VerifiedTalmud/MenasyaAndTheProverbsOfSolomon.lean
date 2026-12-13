import VerifiedTalmud.Catalog
/-! 7a:10. Take the quoted number as the size of a collection of sayings. A selection with at most one representative leaves at least 2,999 sayings outside it. This counts proverbs, not books in the canon. If the three thousand sayings are divided between two groups and each contains at least one, the first group can have any size from one through 2,999. The count alone does not distinguish a particular selection. -/
namespace Talmud.MenasyaAndTheProverbsOfSolomon
open Catalog

def words : List String := ["תניא", "ר'", "שמעון", "בן", "מנסיא", "אומר", "קהלת", "אינו", "מטמא", "את", "הידים", "מפני", "שחכמתו", "של", "שלמה", "היא", "אמרו", "לו", "וכי", "זו", "בלבד", "אמר", "והלא", "כבר", "נאמר", "(מלכים", "א", "ה,", "יב)", "וידבר", "שלשת", "אלפים", "משל", "ואומר", "(משלי", "ל,", "ו)", "אל", "תוסף", "על", "דבריו"]

def room (used : Nat) := 3000-used

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-menasya» then decide ((words.drop 1).take 4 = ["ר'", "שמעון", "בן", "מנסיא"]) else
  if p = «king-solomon» then decide ((words.drop 14).take 1 = ["שלמה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-shimon-b-menasya» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 18).take 4 = ["וכי", "זו", "בלבד", "אמר"] ∧
     (words.drop 29).take 4 = ["וידבר", "שלשת", "אלפים", "משל"]) ∧
    (2999 ≤ room n ↔ n ≤ 1) := by
  refine ⟨by decide, ?_⟩
  unfold room; omega

theorem consequence (a : Nat) :
    (inPassage «rabbi-shimon-b-menasya» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 11).take 5 = ["מפני", "שחכמתו", "של", "שלמה", "היא"] ∧
     (words.drop 18).take 4 = ["וכי", "זו", "בלבד", "אמר"] ∧
     (words.drop 29).take 4 = ["וידבר", "שלשת", "אלפים", "משל"]) ∧
    ((∃ b : Nat, 0 < a ∧ 0 < b ∧ a+b = 3000) ↔ 1 ≤ a ∧ a ≤ 2999) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨b,h,k,e⟩; omega
  · intro h; exact ⟨3000-a,by omega,by omega,by omega⟩

end Talmud.MenasyaAndTheProverbsOfSolomon
