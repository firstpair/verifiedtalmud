import VerifiedTalmud.Catalog
/-! 23b:11, 23b:15. Count eligible participants. The stated requirement concerns the named formula, leaving other forms of invitation open. Rabbi Abbahu explains a pledge of assessed value through the comparison with the valuation of an enslaved person. Use the stated panel of nine lay members and one priest, allowing larger panels containing this composition. The numeric threshold alone cannot enforce that mix. -/
namespace Talmud.TwoDifferentQuorumsOfTen
open Catalog

def paragraph11 : List String := ["ואין", "מזמנין", "על", "המזון", "בשם", "פחות", "מעשרה", "(וכו'):", "כיון", "דבעי", "למימר", "נברך", "לאלהינו", "בציר", "מעשרה", "לאו", "אורח", "ארעא:"]
def paragraph15 : List String := ["ואדם", "כיוצא", "בהן:", "אדם", "מי", "קדוש"]
def context23bp16 : List String := ["אמר", "רבי", "אבהו", "באומר", "דמי", "עלי", "דתניא", "האומר", "דמי", "עלי", "שמין", "אותו", "כעבד", "ועבד", "איתקש", "לקרקעות", "דכתיב", "(ויקרא", "כה,", "מו)", "והתנחלתם", "אותם", "לבניכם", "אחריכם", "לרשת", "אחוזה:"]
def context23bp12 : List String := ["והקרקעות", "תשעה", "וכהן", "ואדם", "כיוצא", "בהן", "(וכו'):", "מנה\"מ"]
def words : List String := paragraph11 ++ paragraph15

def namedInvitation (n : Nat) := 10 ≤ n
def assessment (lay priests : Nat) := 9 ≤ lay ∧ 1 ≤ priests

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((context23bp16.drop 0).take 3 = ["אמר", "רבי", "אבהו"]) else
  false

theorem invitation (n : Nat) :
    ((words.drop 0).take 7 = ["ואין", "מזמנין", "על", "המזון", "בשם", "פחות", "מעשרה"] ∧
     (words.drop 11).take 2 = ["נברך", "לאלהינו"]) ∧
    (¬ namedInvitation n ∧ namedInvitation (n+1) ↔ n = 9) := by
  refine ⟨by decide, ?_⟩
  unfold namedInvitation
  omega

theorem valuePledge (l p : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     (context23bp12.drop 0).take 6 = ["והקרקעות", "תשעה", "וכהן", "ואדם", "כיוצא", "בהן"] ∧
     (context23bp16.drop 3).take 3 = ["באומר", "דמי", "עלי"] ∧
     (context23bp16.drop 10).take 6 = ["שמין", "אותו", "כעבד", "ועבד", "איתקש", "לקרקעות"] ∧
     (words.drop 18).take 6 = ["ואדם", "כיוצא", "בהן:", "אדם", "מי", "קדוש"]) ∧
    ((assessment l p → namedInvitation (l+p)) ∧ namedInvitation 10 ∧ ¬ assessment 10 0) := by
  refine ⟨by decide, ?_⟩
  unfold assessment namedInvitation
  omega

end Talmud.TwoDifferentQuorumsOfTen
