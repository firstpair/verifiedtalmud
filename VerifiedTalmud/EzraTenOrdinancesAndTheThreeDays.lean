import VerifiedTalmud.Catalog
/-! 82a:3–5. Two concern Torah reading (Shabbat afternoon; Monday and Thursday), one the courts on those days, six household and market matters (laundry, garlic, baking early, the breechcloth, combing before immersion, peddlers), and one immersion after a seminal emission. The interpreters read the three days without water as three days without Torah, so the earlier prophets already ensured no gap of three days. -/
namespace Talmud.EzraTenOrdinancesAndTheThreeDays
open Catalog

def paragraph3 : List String := ["עשרה", "תקנות", "תיקן", "עזרא", "שקורין", "במנחה", "בשבת", "וקורין", "בשני", "ובחמישי", "ודנין", "בשני", "ובחמישי", "ומכבסים", "בחמישי", "בשבת", "ואוכלין", "שום", "בערב", "שבת", "ושתהא", "אשה", "משכמת", "ואופה", "ושתהא", "אשה", "חוגרת", "בסינר", "ושתהא", "אשה", "חופפת", "וטובלת", "ושיהו", "רוכלין", "מחזירין", "בעיירות", "ותיקן", "טבילה", "לבעלי", "קריין:"]
def paragraph4 : List String := ["שיהו", "קוראין", "במנחה", "בשבת", "משום", "יושבי", "קרנות:"]
def paragraph5 : List String := ["ושיהו", "קוראין", "בשני", "ובחמישי", "עזרא", "תיקן", "והא", "מעיקרא", "הוה", "מיתקנא", "דתניא", "(שמות", "טו,", "כב)", "וילכו", "שלשת", "ימים", "במדבר", "ולא", "מצאו", "מים", "דורשי", "רשומות", "אמרו", "אין", "מים", "אלא", "תורה", "שנאמר", "(ישעיהו", "נה,", "א)", "הוי", "כל", "צמא", "לכו", "למים"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev withoutTorahTooLong (daysWithout : Nat) : Bool := decide (daysWithout ≥ 3)

def inPassage (p : Person) : Bool :=
  if p = «ezra» then decide ((words.drop 3).take 1 = ["עזרא"]) else
  false

theorem textualCase (reading courts household immersion : Nat) :
    (inPassage «ezra» = true ∧
     (words.drop 0).take 4 = ["עשרה", "תקנות", "תיקן", "עזרא"]) ∧
    (reading = 2 → courts = 1 → household = 6 → immersion = 1 → reading + courts + household + immersion = 10) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «ezra» = true ∧
     (words.drop 51).take 6 = ["עזרא", "תיקן", "והא", "מעיקרא", "הוה", "מיתקנא"]) ∧
    (withoutTorahTooLong 3 = true ∧ withoutTorahTooLong 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EzraTenOrdinancesAndTheThreeDays
