import VerifiedTalmud.Catalog
/-! 103a:11–12. The flag records that the two letters are two different names, that is, different letters. Let n be the letters of the whole word and k those written. The verse teaches that part suffices. -/
namespace Talmud.TwoLettersTwoNames
open Catalog

def paragraph11 : List String := ["א\"ר", "יהודה", "מצינו:", "אלא", "ר'", "יהודה", "שתי", "אותיות", "והן", "שני", "שמות", "הוא", "דמחייב", "שתי", "אותיות", "והן", "שם", "אחד", "לא", "מחייב"]
def paragraph12 : List String := ["והתניא", "(ויקרא", "ד,", "כב)", "ועשה", "אחת", "יכול", "עד", "שיכתוב", "כל", "השם", "ועד", "שיארוג", "כל", "הבגד", "ועד", "שיעשה", "כל", "הנפה", "ת\"ל", "מאחת"]

def words : List String := paragraph11 ++ paragraph12
abbrev liable (letters : Nat) (twoNames : Bool) := decide (2 ≤ letters) && twoNames

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 3 = ["ר'", "יהודה", "שתי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 7 = ["שתי", "אותיות", "והן", "שני", "שמות", "הוא", "דמחייב"]) ∧
    (liable 2 d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (k n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 26).take 5 = ["יכול", "עד", "שיכתוב", "כל", "השם"]) ∧
    (k = 2 → 2 < n → k < n) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwoLettersTwoNames
