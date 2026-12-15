import VerifiedTalmud.Catalog
/-! 22b:8–11. Model the enclosed courtyard with through traffic. Assume its partitions retain force for Shabbat. The suggested attribution to Rabbi Yehuda is challenged. Hold partition validity fixed and vary public passage to isolate the impurity classification. -/
namespace Talmud.OneCourtyardTwoDomainTests
open Catalog

def paragraph8 : List String := ["איתיביה", "חצר", "שהרבים", "נכנסין", "לה", "בזו", "ויוצאין", "בזו", "רה\"ר", "לטומאה", "ורשות", "היחיד", "לשבת"]
def paragraph9 : List String := ["מני", "אילימא", "רבנן", "השתא", "ומה", "התם", "דניחא", "תשמישתיה", "אמרי", "רבנן", "לא", "אתו", "רבים", "ומבטלי", "מחיצתא", "הכא", "דלא", "ניחא", "תשמישתיה", "לא", "כ\"ש"]
def paragraph10 : List String := ["אלא", "לאו", "ר'", "יהודה", "היא"]
def paragraph11 : List String := ["לא", "לעולם", "רבנן", "ורה\"ר", "לטומאה", "איצטריכא", "ליה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev publicFor (impurity throughTraffic partition : Bool) := if impurity then throughTraffic else !partition

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 36).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 12 = ["חצר", "שהרבים", "נכנסין", "לה", "בזו", "ויוצאין", "בזו", "רה\"ר", "לטומאה", "ורשות", "היחיד", "לשבת"]) ∧
    (publicFor true true true = true ∧ publicFor false true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 34).take 5 = ["אלא", "לאו", "ר'", "יהודה", "היא"] ∧
     (words.drop 39).take 7 = ["לא", "לעולם", "רבנן", "ורה\"ר", "לטומאה", "איצטריכא", "ליה"]) ∧
    ((publicFor true t true ≠ publicFor false t true) ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.OneCourtyardTwoDomainTests
