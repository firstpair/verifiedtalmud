import VerifiedTalmud.Catalog
/-! 28a:11–12. A true flag marks intention for the wrong time, a false one intention for the wrong place. Both disqualify. Count the hoof hide of small cattle, the head hide of a tender calf and the hide under the tail. -/
namespace Talmud.HideUnderTheTail
open Catalog

def paragraph11 : List String := ["מיתיבי", "השוחט", "את", "העולה", "להקטיר", "כזית", "מעור", "שתחת", "האליה", "חוץ", "למקומו", "פסול", "ואין", "בו", "כרת", "חוץ", "לזמנו", "פיגול", "וחייבין", "עליו", "כרת"]
def paragraph12 : List String := ["אלעזר", "בן", "יהודה", "איש", "אבלי'", "אומר", "משום", "רבי", "יעקב", "וכן", "היה", "רבי", "שמעון", "בן", "יהודה", "איש", "כפר", "עיכוס", "אומר", "משום", "ר'", "שמעון", "אחד", "עור", "בית", "הפרסות", "בהמה", "דקה", "ואחד", "עור", "הראש", "של", "עגל", "הרך", "ואחד", "עור", "שתחת", "האליה", "וכל", "שמנו", "חכמים", "גבי", "טומאה", "ואלו", "שעורותיהן", "כבשרן", "להביא", "עור", "של", "בית", "הבושת", "חוץ", "למקומו", "פסול", "ואין", "בו", "כרת", "חוץ", "לזמנו", "פיגול", "וחייבין", "עליו", "כרת"]

def words : List String := paragraph11 ++ paragraph12
abbrev karet (wrongTime : Bool) := wrongTime

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-yehudah» then decide ((words.drop 33).take 6 = ["שמעון", "בן", "יהודה", "איש", "כפר", "עיכוס"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 42).take 3 = ["שמעון", "אחד", "עור"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-shimon-b-yehudah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 9).take 12 = ["חוץ", "למקומו", "פסול", "ואין", "בו", "כרת", "חוץ", "לזמנו", "פיגול", "וחייבין", "עליו", "כרת"]) ∧
    (karet w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (a b c : Nat) :
    (inPassage «rabbi-shimon-b-yehudah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 43).take 16 = ["אחד", "עור", "בית", "הפרסות", "בהמה", "דקה", "ואחד", "עור", "הראש", "של", "עגל", "הרך", "ואחד", "עור", "שתחת", "האליה"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HideUnderTheTail
