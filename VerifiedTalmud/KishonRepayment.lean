import VerifiedTalmud.Catalog
/-! 15a:17–18. Interpret one and a half times the original count as an exact integer ratio. For each two given up the promise returns three. Kishon is named as guarantor. With this assurance, the illustrative counts of 600 and 900 in the aligned explanation meet the promise. -/
namespace Talmud.KishonRepayment
open Catalog

def paragraph17 : List String := ["אמר", "לו", "הקב\"ה", "לשר", "של", "ים", "פלוט", "אותם", "ליבשה", "אמר", "לפניו", "רבש\"ע", "כלום", "יש", "עבד", "שנותן", "לו", "רבו", "מתנה", "וחוזר", "ונוטלה", "הימנו", "אמר", "לו", "אני", "נותן", "לך", "אחד", "ומחצה", "שבהם"]
def paragraph18 : List String := ["אמר", "לפניו", "רבש\"ע", "כלום", "יש", "עבד", "שתובע", "את", "רבו", "אמר", "לו", "נחל", "קישון", "יהיה", "ערב", "מיד", "פלטן", "ליבשה", "דכתיב", "(שמות", "יד,", "ל)", "וירא", "ישראל", "את", "מצרים", "מת", "על", "וגו'"]

def words : List String := paragraph17 ++ paragraph18
def promise (initial replacement : Nat) : Prop := 2 * replacement = 3 * initial
def releases (hasGuarantor : Bool) := hasGuarantor

theorem textualCase (n r : Nat) :
    ((words.drop 24).take 6 = ["אני", "נותן", "לך", "אחד", "ומחצה", "שבהם"]) ∧
    (promise (2*n) r ↔ r = 3*n) := by
  refine ⟨by decide, ?_⟩
  unfold promise
  omega

theorem consequence  :
    ((words.drop 41).take 7 = ["נחל", "קישון", "יהיה", "ערב", "מיד", "פלטן", "ליבשה"]) ∧
    (releases true = true ∧ promise 600 900) := by
  refine ⟨by decide, ?_⟩
  simp [releases, promise]

end Talmud.KishonRepayment
