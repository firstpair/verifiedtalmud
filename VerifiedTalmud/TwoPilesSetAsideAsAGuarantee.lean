import VerifiedTalmud.Catalog
/-! 23b:9–12. The first flag says the two piles were set aside as a guarantee; the second that the owner has atoned with one of them. Rabbi Ami assigns the second pile to gift offerings once atonement is achieved. The Gemara says Rabbi spoke only of money set aside in place of lost money, but for a guarantee he concedes that after atonement the remainder goes to gift offerings. -/
namespace Talmud.TwoPilesSetAsideAsAGuarantee
open Catalog

def paragraph9 : List String := ["א\"ר", "אמי", "המפריש", "שני", "ציבורי", "מעות", "לאחריות", "מתכפר", "באחד", "מהן", "ושני", "יפלו", "לנדבה"]
def paragraph10 : List String := ["אליבא", "דמאן", "אילימא", "אליבא", "דרבי", "פשיטא", "דיפלו", "לנדבה", "ע\"כ", "לא", "קאמר", "רבי", "אלא", "במפריש", "לאבוד", "אבל", "לאחריות", "מודה"]
def paragraph11 : List String := ["ואלא", "אליבא", "דרבנן", "פשיטא", "ליה", "דיפלו", "לנדבה", "ק\"ו", "השתא", "מפריש", "לאיבוד", "אמור", "רבנן", "לאו", "כאיבוד", "דמי", "לאחריות", "מיבעיא"]
def paragraph12 : List String := ["ואלא", "אליבא", "דר\"ש", "איצטריכא", "ליה", "מהו", "דתימא", "לית", "ליה", "לר\"ש", "נדבה", "קמ\"ל", "דאית", "ליה", "נדבה"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev surplusToGiftOfferings (forGuarantee atoned : Bool) : Bool := forGuarantee && atoned

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 1).take 2 = ["אמי", "המפריש"]) else
  if p = «rabi» then decide ((words.drop 17).take 2 = ["דרבי", "פשיטא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 1).take 6 = ["אמי", "המפריש", "שני", "ציבורי", "מעות", "לאחריות"]) ∧
    (surplusToGiftOfferings true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 28).take 3 = ["אבל", "לאחריות", "מודה"]) ∧
    (surplusToGiftOfferings g true = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.TwoPilesSetAsideAsAGuarantee
