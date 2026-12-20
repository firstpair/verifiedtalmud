import VerifiedTalmud.Catalog
/-! 61b:17. Compare the rule for students without permission with the duration agreed upon by the spouses. Test only the permission condition, keeping customary arrangements separate. For each month away, Rav describes one month at home and Rabbi Yoḥanan two. Count whole cycles only. These are answers about ordinary practice, separate from the legal permission question. -/
namespace Talmud.PermissionAndTimeAwayForStudy
open Catalog

def words : List String := ["התלמידים", "יוצאין", "לתלמוד", "וכו':", "ברשות", "כמה", "כמה", "דבעי"]
def context61bp10 : List String := ["התלמידים", "יוצאין", "לתלמוד", "תורה", "שלא", "ברשות", "שלשים", "יום", "הפועלים", "שבת", "אחת", "העונה", "האמורה", "בתורה", "הטיילין", "בכל", "יום", "הפועלים", "שתים", "בשבת", "החמרים", "אחת", "בשבת", "הגמלים", "אחת", "לשלשים", "יום", "הספנים", "אחת", "לששה", "חדשים", "דברי", "רבי", "אליעזר:"]
def context62ap1 : List String := ["אורחא", "דמילתא", "כמה", "אמר", "רב", "חדש", "כאן", "וחדש", "בבית", "שנאמר", "(דברי", "הימים", "א", "כז,", "א)", "לכל", "דבר", "המחלקות", "הבאה", "והיוצאת", "חדש", "בחדש", "לכל", "חדשי", "השנה", "ור'", "יוחנן", "אמר", "חדש", "כאן", "ושנים", "בביתו", "שנאמר", "(מלכים", "א", "ה,", "כח)", "חדש", "יהיו", "בלבנון", "שנים", "חדשים", "בביתו"]


def withinLimit (agreed : Bool) (days : Nat) := agreed = true ∨ days ≤ 30
def homeMonths (trips homePerTrip : Nat) := trips * homePerTrip

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context62ap1.drop 3).take 2 = ["אמר", "רב"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context62ap1.drop 26).take 2 = ["יוחנן", "אמר"]) else
  false

theorem consent (d : Nat) :
    ((context61bp10.drop 0).take 8 = ["התלמידים", "יוצאין", "לתלמוד", "תורה", "שלא", "ברשות", "שלשים", "יום"] ∧
     (words.drop 0).take 8 = ["התלמידים", "יוצאין", "לתלמוד", "וכו':", "ברשות", "כמה", "כמה", "דבעי"]) ∧
    ((withinLimit true d ∧ ¬ withinLimit false d) ↔ 30 < d) := by
  refine ⟨by decide, ?_⟩
  simp [withinLimit] <;> omega

theorem custom (n : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context62ap1.drop 5).take 4 = ["חדש", "כאן", "וחדש", "בבית"] ∧
     (context62ap1.drop 28).take 4 = ["חדש", "כאן", "ושנים", "בביתו"] ∧
     (words.drop 4).take 2 = ["ברשות", "כמה"]) ∧
    (homeMonths n 2 = homeMonths n 1 + n ∧ (homeMonths n 1 = homeMonths n 2 ↔ n = 0)) := by
  refine ⟨by decide, ?_⟩
  unfold homeMonths
  omega

end Talmud.PermissionAndTimeAwayForStudy
