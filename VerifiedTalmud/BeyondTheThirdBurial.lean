import VerifiedTalmud.Catalog
/-! 102a:1. Use the four-to-eight range addressed by Shimon ben Yehuda in Rabbi Shimon’s name. Limit the comparison to one, two or three suitably placed bodies, measuring the outer span. Fix the initial cluster and examine just the first two searches. A single find at the first endpoint then warrants another twenty cubits. -/
namespace Talmud.BeyondTheThirdBurial
open Catalog

def words : List String := ["מצא", "שלשה", "אם", "יש", "ביניהן", "מארבע", "עד", "שמונה", "הרי", "זו", "שכונת", "קברות", "ובודק", "ממנו", "ולהלן", "עשרים", "אמה", "מצא", "אחד", "בסוף", "עשרים", "אמה", "בודק", "ממנו", "ולהלן", "כ'", "אמה", "שרגלים", "לדבר", "שאילו", "מתחלה", "מצאו", "נוטלו", "ואת", "תפוסתו"]
def context101bp8 : List String := ["תנן", "התם", "המוצא", "מת", "מושכב", "כדרכו", "נוטלו", "ואת", "תפוסתו", "שנים", "נוטלן", "ואת", "תפוסתן"]
def context102ap3 : List String := ["לעולם", "ר'", "שמעון", "היא", "והאי", "תנא", "הוא", "דתניא", "מצאן", "רצופין", "ואין", "ביניהן", "מד'", "אמות", "עד", "ח'", "יש", "להן", "תפוסה", "ואין", "להן", "שכונת", "קברות", "רבי", "שמעון", "בן", "יהודה", "אומר", "משום", "ר'", "שמעון", "רואין", "את", "האמצעיים", "כאילו", "אינן", "והשאר", "מצטרפין", "מד'", "אמות", "ועד", "ח'"]


def cluster (n distance : Nat) := n = 3 ∧ 4 ≤ distance ∧ distance ≤ 8
def searchLength (further : Bool) : Nat := if further then 40 else 20

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context102ap3.drop 28).take 3 = ["משום", "ר'", "שמעון"]) else
  if p = «rabbi-shimon-b-yehudah» then decide ((context102ap3.drop 23).take 4 = ["רבי", "שמעון", "בן", "יהודה"]) else
  false

theorem threshold (n d : Nat) :
    (inPassage «rabbi-shimon-b-yehudah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (context101bp8.drop 9).take 4 = ["שנים", "נוטלן", "ואת", "תפוסתן"] ∧
     (words.drop 0).take 12 = ["מצא", "שלשה", "אם", "יש", "ביניהן", "מארבע", "עד", "שמונה", "הרי", "זו", "שכונת", "קברות"]) ∧
    (n ≤ 3 → (cluster n d ↔ 2 < n ∧ 4 ≤ d ∧ d ≤ 8)) := by
  refine ⟨by decide, ?_⟩
  unfold cluster
  omega

theorem continuation (found : Bool) :
    ((words.drop 17).take 10 = ["מצא", "אחד", "בסוף", "עשרים", "אמה", "בודק", "ממנו", "ולהלן", "כ'", "אמה"]) ∧
    (searchLength found = 20 + (if found then 20 else 0)) := by
  refine ⟨by decide, ?_⟩
  cases found <;> decide

end Talmud.BeyondTheThirdBurial
