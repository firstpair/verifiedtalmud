import VerifiedTalmud.Catalog
/-! 4b:17. Take the ark in this account as nine handbreadths high. The cover is measured in the same units. In the explanations of Rabbi Yosei’s report concerning Moses and Elijah, compare the two sides of an idealized ten-unit boundary. Directions are modeled by strict inequalities without physical claims about the heavens. -/
namespace Talmud.TheArkCoverAndTenHandbreadths
open Catalog

def words : List String := ["ארון", "תשעה", "וכפורת", "טפח", "הרי", "כאן", "עשרה", "וכתיב", "(שמות", "כה,", "כב)", "ונועדתי", "לך", "שם", "ודברתי", "אתך", "מעל", "הכפורת"]
def context5ap1 : List String := ["ותניא", "ר'", "יוסי", "אומר", "מעולם", "לא", "ירדה", "שכינה", "למטה", "ולא", "עלו", "משה", "ואליהו", "למרום", "שנאמר", "(תהלים", "קטו,", "טז)", "השמים", "שמים", "לה'", "והארץ", "נתן", "לבני", "אדם"]
def context5ap2 : List String := ["ולא", "ירדה", "שכינה", "למטה", "והכתיב", "(שמות", "יט,", "כ)", "וירד", "ה'", "על", "הר", "סיני", "למעלה", "מעשרה", "טפחים", "והכתיב", "(זכריה", "יד,", "ד)", "ועמדו", "רגליו", "ביום", "ההוא", "על", "הר", "הזיתים", "למעלה", "מעשרה", "טפחים"]
def context5ap3 : List String := ["ולא", "עלו", "משה", "ואליהו", "למרום", "והכתיב", "(שמות", "יט,", "ג)", "ומשה", "עלה", "אל", "האלהים", "למטה", "מעשרה", "והכתיב", "(מלכים", "ב", "ב,", "יא)", "ויעל", "אליהו", "בסערה", "השמים", "למטה", "מעשרה", "והכתיב", "(איוב", "כו,", "ט)", "מאחז", "פני", "כסא", "פרשז", "עליו", "עננו", "ואמר", "ר'", "תנחום", "מלמד", "שפירש", "שדי", "מזיו", "שכינתו", "ועננו", "עליו", "למטה", "מעשרה"]


def top (cover : Nat) := 9 + cover

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((context5ap1.drop 1).take 3 = ["ר'", "יוסי", "אומר"]) else
  if p = «moses» then decide ((context5ap1.drop 11).take 1 = ["משה"]) else
  if p = «elijah» then decide ((context5ap1.drop 12).take 1 = ["ואליהו"]) else
  false

theorem oneHandbreadth (c : Nat) :
    ((words.drop 0).take 7 = ["ארון", "תשעה", "וכפורת", "טפח", "הרי", "כאן", "עשרה"]) ∧
    ((10 ≤ top c ↔ 1 ≤ c) ∧ (top c = 10 ↔ c = 1)) := by
  refine ⟨by decide, ?_⟩
  unfold top
  omega

theorem twoSidesOfTheLimit (lower upper : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «moses» = true ∧
     inPassage «elijah» = true ∧
     (context5ap2.drop 13).take 3 = ["למעלה", "מעשרה", "טפחים"] ∧
     (context5ap3.drop 13).take 2 = ["למטה", "מעשרה"] ∧
     (words.drop 14).take 4 = ["ודברתי", "אתך", "מעל", "הכפורת"]) ∧
    (lower < top 1 → top 1 < upper → lower < 10 ∧ 10 < upper ∧ 2 ≤ upper - lower) := by
  refine ⟨by decide, ?_⟩
  unfold top
  omega

end Talmud.TheArkCoverAndTenHandbreadths
