import VerifiedTalmud.Catalog
/-! 43a:10, 43a:11–12. Model Rabbi Yitzḥak’s restriction and the answer that one already needs the vessel’s place. Changing the latter condition matters only if the object to be protected cannot be moved. The egg remains unavailable. Selected stones and the parallel leftover bricks have their own use. Both covers are allowed together exactly when the independent reason also applies in the egg case. -/
namespace Talmud.TheEggAndUsableStones
open Catalog

def paragraph10 : List String := ["א\"ר", "יצחק", "כשם", "שאין", "נותנין", "כלי", "תחת", "תרנגולת", "לקבל", "ביצתה", "כך", "אין", "כופין", "עליה", "כלי", "בשביל", "שלא", "תשבר", "קסבר", "אין", "כלי", "ניטל", "אלא", "לדבר", "הניטל", "בשבת", "מיתיבי", "כל", "הני", "תיובתא", "ושני", "בצריך", "למקומו"]
def paragraph11 : List String := ["תא", "שמע", "אחת", "ביצה", "שנולדה", "בשבת", "ואחת", "ביצה", "שנולדה", "ביום", "טוב", "אין", "מטלטלין", "לא", "לכסות", "בה", "את", "הכלי", "ולסמוך", "בה", "כרעי", "המטה", "אבל", "כופה", "עליה", "כלי", "בשביל", "שלא", "תשבר", "הכא", "נמי", "בצריך", "למקומו."]
def paragraph12 : List String := ["ת\"ש", "פורסין", "מחצלות", "על", "גבי", "אבנים", "בשבת", "באבנים", "מקורזלות", "דחזיין", "לבית", "הכסא"]
def context43ap13 : List String := ["ת\"ש", "פורסין", "מחצלות", "על", "גבי", "לבנים", "בשבת", "דאישתיור", "מבנינא", "דחזיין", "למיזגא", "עלייהו"]
def words : List String := paragraph10 ++ paragraph11 ++ paragraph12

def mayMoveCover (usable needsPlace : Bool) := usable || needsPlace

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 0).take 2 = ["א\"ר", "יצחק"]) else
  false

theorem existingReason (u : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 19).take 7 = ["אין", "כלי", "ניטל", "אלא", "לדבר", "הניטל", "בשבת"] ∧
     (words.drop 30).take 3 = ["ושני", "בצריך", "למקומו"]) ∧
    (mayMoveCover u false ≠ mayMoveCover u true ↔ u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem twoReplies (e s : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (context43ap13.drop 7).take 5 = ["דאישתיור", "מבנינא", "דחזיין", "למיזגא", "עלייהו"] ∧
     (words.drop 55).take 7 = ["אבל", "כופה", "עליה", "כלי", "בשביל", "שלא", "תשבר"] ∧
     (words.drop 73).take 5 = ["באבנים", "מקורזלות", "דחזיין", "לבית", "הכסא"]) ∧
    ((mayMoveCover false e && mayMoveCover true s) = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases s <;> decide

end Talmud.TheEggAndUsableStones
