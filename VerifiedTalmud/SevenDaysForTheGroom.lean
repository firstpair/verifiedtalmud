import VerifiedTalmud.Catalog
/-! 7b:10–11. Both are counted in days. Rabbi Yehuda grants seven in each case. Rank the two matters. Waiting granted for the lesser is granted for the greater. The speaker is Rabbi, abbreviated in the text. -/
namespace Talmud.SevenDaysForTheGroom
open Catalog

def paragraph10 : List String := ["מכאן", "אמרו", "חתן", "שנולד", "בו", "נגע", "נותנין", "לו", "ז'", "ימי", "המשתה", "לו", "ולביתו", "ולכסותו", "וכן", "ברגל", "נותנין", "לו", "שבעת", "ימי", "הרגל", "דברי", "רבי", "יהודה"]
def paragraph11 : List String := ["ר'", "אומר", "אינו", "צריך", "הרי", "הוא", "אומר", "(ויקרא", "יד,", "לו)", "וצוה", "הכהן", "ופנו", "את", "הבית", "אם", "ממתינים", "לו", "לדבר", "הרשות", "כל", "שכן", "לדבר", "מצוה"]

def words : List String := paragraph10 ++ paragraph11


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 23).take 1 = ["יהודה"]) else
  false

theorem textualCase (feast festival : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 14).take 7 = ["וכן", "ברגל", "נותנין", "לו", "שבעת", "ימי", "הרגל"]) ∧
    (feast = 7 → festival = 7 → feast = festival) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (optional duty : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 39).take 9 = ["אם", "ממתינים", "לו", "לדבר", "הרשות", "כל", "שכן", "לדבר", "מצוה"]) ∧
    (optional < duty → ¬ (duty ≤ optional)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SevenDaysForTheGroom
