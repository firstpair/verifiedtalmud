import VerifiedTalmud.Catalog
/-! 9a:4. Model the passage’s whole-day comparison with six short months as the reference. Beyond six each extra short month adds a day. Apply the preceding intercalation adjustment modeled on Rav Mesharshiya’s explanation. At most one day remains through Ulla’s limit of eight, but not at nine. -/
namespace Talmud.EightShortMonthsAndTheMoon
open Catalog

def words : List String := ["מאי", "שנא", "תשעה", "דלא", "דאם", "כן", "מייתרא", "סיהרא", "תלתא", "יומי", "השתא", "נמי", "קא", "מייתרא", "תרי", "יומי"]
def context9ap3 : List String := ["עולא", "אמר", "לא", "נראה", "לחכמים", "לחסר", "יתר", "על", "שמונה", "ומאי", "טעמא", "קאמר", "מה", "טעם", "אין", "פוחתים", "מארבעה", "חדשים", "המעוברים", "בשנה", "משום", "דלא", "נראה", "לחכמים", "לחסר", "יתר", "על", "שמונה"]
def context9ap5 : List String := ["כדאמר", "רב", "משרשיא", "כגון", "שהיתה", "שנה", "מעוברת", "הכא", "נמי", "כגון", "שהיתה", "שנה", "שלפניה", "מעוברת", "דל", "ירחא", "חסירא", "בהדי", "ירחא", "מליא"]
def context9ap6 : List String := ["ואכתי", "איכא", "חד", "יומא", "סברי", "איתחזויי", "איתחזי", "ואנן", "לאו", "אדעתין"]


def leadDays (short : Nat) := short - 6
def adjusted (short : Nat) := leadDays short - 1

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((context9ap3.drop 0).take 2 = ["עולא", "אמר"]) else
  if p = «rav-mesharshiya» then decide ((context9ap5.drop 0).take 3 = ["כדאמר", "רב", "משרשיא"]) else
  false

theorem excess (n : Nat) :
    (inPassage «ulla» = true ∧
     (words.drop 0).take 4 = ["מאי", "שנא", "תשעה", "דלא"] ∧
     (words.drop 6).take 4 = ["מייתרא", "סיהרא", "תלתא", "יומי"] ∧
     (words.drop 13).take 3 = ["מייתרא", "תרי", "יומי"]) ∧
    (6 ≤ n → leadDays (n+1) = leadDays n + 1 ∧ leadDays 9 = 3 ∧ leadDays 8 = 2) := by
  refine ⟨by decide, ?_⟩
  unfold leadDays
  omega

theorem intercalation (n : Nat) :
    (inPassage «ulla» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     (context9ap6.drop 0).take 4 = ["ואכתי", "איכא", "חד", "יומא"] ∧
     (words.drop 10).take 6 = ["השתא", "נמי", "קא", "מייתרא", "תרי", "יומי"]) ∧
    (adjusted 8 = 1 ∧ (adjusted n ≤ 1 ↔ n ≤ 8)) := by
  refine ⟨by decide, ?_⟩
  unfold adjusted leadDays
  omega

end Talmud.EightShortMonthsAndTheMoon
