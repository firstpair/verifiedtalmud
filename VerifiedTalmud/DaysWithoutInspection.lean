import VerifiedTalmud.Catalog
/-! 7b:9. Use the bridal or festival week from Rabbi Yehuda’s derivation, also accepted through the house analogy in the following opinion. Index the first day as one. This only excludes this week and does not require inspection on day eight. Abaye sees different derivations. For Rava’s distinction model admission of a discretionary reason as a switch. A recognized celebration already justifies deferral either way. -/
namespace Talmud.DaysWithoutInspection
open Catalog

def words : List String := ["למימרא", "דבכהן", "תליא", "מילתא", "אין", "והתניא", "(ויקרא", "יג,", "יד)", "וביום", "הראות", "בו", "יש", "יום", "שאתה", "רואה", "בו", "ויש", "יום", "שאי", "אתה", "רואה", "בו"]
def context7bp10 : List String := ["מכאן", "אמרו", "חתן", "שנולד", "בו", "נגע", "נותנין", "לו", "ז'", "ימי", "המשתה", "לו", "ולביתו", "ולכסותו", "וכן", "ברגל", "נותנין", "לו", "שבעת", "ימי", "הרגל", "דברי", "רבי", "יהודה"]
def context7bp11 : List String := ["ר'", "אומר", "אינו", "צריך", "הרי", "הוא", "אומר", "(ויקרא", "יד,", "לו)", "וצוה", "הכהן", "ופנו", "את", "הבית", "אם", "ממתינים", "לו", "לדבר", "הרשות", "כל", "שכן", "לדבר", "מצוה"]
def context7bp12 : List String := ["מאי", "בינייהו", "אמר", "אביי", "משמעות", "דורשין", "איכא", "בינייהו", "ורבא", "אמר", "דבר", "הרשות", "איכא", "בינייהו"]


def defer (celebration ordinaryReason allowOrdinary : Bool) :=
  celebration || (ordinaryReason && allowOrdinary)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context7bp10.drop 21).take 3 = ["דברי", "רבי", "יהודה"]) else
  if p = «rabi» then decide ((context7bp11.drop 0).take 7 = ["ר'", "אומר", "אינו", "צריך", "הרי", "הוא", "אומר"]) else
  if p = «abaye» then decide ((context7bp12.drop 2).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((context7bp12.drop 8).take 2 = ["ורבא", "אמר"]) else
  false

theorem days (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabi» = true ∧
     (context7bp10.drop 16).take 5 = ["נותנין", "לו", "שבעת", "ימי", "הרגל"] ∧
     (words.drop 12).take 11 = ["יש", "יום", "שאתה", "רואה", "בו", "ויש", "יום", "שאי", "אתה", "רואה", "בו"]) ∧
    (1 ≤ n → (¬(1 ≤ n ∧ n ≤ 7) ↔ 8 ≤ n)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem difference (c o : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["למימרא", "דבכהן", "תליא", "מילתא"]) ∧
    (defer c o true ≠ defer c o false ↔ c = false ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases o <;> decide

end Talmud.DaysWithoutInspection
