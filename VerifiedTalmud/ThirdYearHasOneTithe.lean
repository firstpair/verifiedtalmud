import VerifiedTalmud.Catalog
/-! 12b:2–3. Rabbi Yehoshua ben Levi reads “the year of tithing” as a year with only one of the two later tithes: first tithe and poor man’s tithe, with second tithe set aside. The flags mark the third year and the comparison of first tithe to an inheritance, which never lapses. -/
namespace Talmud.ThirdYearHasOneTithe
open Catalog

def paragraph2 : List String := ["מנה\"מ", "אמר", "ריב\"ל", "(דברים", "כו,", "יב)", "כי", "תכלה", "לעשר", "את", "כל", "מעשר", "תבואתך", "בשנה", "השלישית", "שנת", "המעשר", "שנה", "שאין", "בה", "אלא", "מעשר", "אחד", "הא", "כיצד", "מעשר", "ראשון", "ומעשר", "עני", "ומעשר", "שני", "יבטל"]
def paragraph3 : List String := ["או", "אינו", "אלא", "אף", "מעשר", "ראשון", "נמי", "יבטל", "ת\"ל", "(במדבר", "יח,", "כו)", "ואל", "הלוים", "תדבר", "ואמרת", "אליהם", "כי", "תקחו", "מאת", "בני", "ישראל", "את", "המעשר", "אשר", "נתתי", "לכם", "מאתם", "בנחלתכם", "הקישו", "הכתוב", "לנחלה", "מה", "נחלה", "אין", "לה", "הפסק", "אף", "מעשר", "ראשון", "אין", "לו", "הפסק"]

def words : List String := paragraph2 ++ paragraph3
abbrev tithes (first poor second : Nat) : Nat := first + poor + second
abbrev firstTitheGiven (thirdYear likeInheritance : Bool) := likeInheritance || !thirdYear

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 2).take 1 = ["ריב\"ל"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 17).take 6 = ["שנה", "שאין", "בה", "אלא", "מעשר", "אחד"]) ∧
    (tithes 1 1 0 = 2 ∧ tithes 1 0 n = 1 + n) := by
  refine ⟨by decide, ?_⟩
  unfold tithes
  omega

theorem consequence (y l : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 64).take 11 = ["מה", "נחלה", "אין", "לה", "הפסק", "אף", "מעשר", "ראשון", "אין", "לו", "הפסק"]) ∧
    (firstTitheGiven y true = true ∧ firstTitheGiven false l = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases l <;> decide

end Talmud.ThirdYearHasOneTithe
