import VerifiedTalmud.Catalog
/-! 54b:8–10. The first flag is the supposition that the Sages fixed the sum so as not to shame one who lacks means. The Mishnah teaches that he may add. Rabbi Aivu, who cites Rabbi Yannai, has no catalog entry. Count the woman who sells her contract, the one who waives it and the rebellious wife as one case each. The list continues in the following lines. -/
namespace Talmud.AddedSumLikeTheContract
open Catalog

def paragraph8 : List String := ["גמ׳", "פשיטא", "מהו", "דתימא", "קיצותא", "עבדו", "רבנן", "שלא", "לבייש", "את", "מי", "שאין", "לו", "קמ\"ל:"]
def paragraph9 : List String := ["[אם", "רצה", "להוסיף", "כו']:", "רצה", "לכתוב", "לה", "לא", "קתני", "אלא", "רצה", "להוסיף", "מסייע", "ליה", "לר'", "איבו", "אמר", "רבי", "ינאי", "דאמר", "ר'", "איבו", "אמר", "רבי", "ינאי", "תנאי", "כתובה", "ככתובה", "דמי"]
def paragraph10 : List String := ["נפקא", "מינה", "למוכרת", "ולמוחלת", "למורדת"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev fixedCeiling (sagesFixed mayAdd : Bool) := sagesFixed && !mayAdd

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 30).take 3 = ["אמר", "רבי", "ינאי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 4).take 9 = ["קיצותא", "עבדו", "רבנן", "שלא", "לבייש", "את", "מי", "שאין", "לו"]) ∧
    (fixedCeiling s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a b c : Nat) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 43).take 5 = ["נפקא", "מינה", "למוכרת", "ולמוחלת", "למורדת"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AddedSumLikeTheContract
