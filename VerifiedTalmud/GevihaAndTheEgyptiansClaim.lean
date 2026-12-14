import VerifiedTalmud.Catalog
/-! 91a:11–13. The numbers are the 600,000 men and the 430 years of the sojourn; he demanded wages for that labour. The flag marks finding an answer, the number the days granted. They asked three days, found no answer, and fled. -/
namespace Talmud.GevihaAndTheEgyptiansClaim
open Catalog

def paragraph11 : List String := ["אמר", "גביהא", "בן", "פסיסא", "לחכמים", "תנו", "לי", "רשות", "ואלך", "ואדון", "עמהן", "לפני", "אלכסנדרוס", "אם", "ינצחוני", "אמרו", "להם", "הדיוט", "שבנו", "נצחתם", "ואם", "אני", "אנצח", "אותם", "אמרו", "להם", "תורת", "משה", "רבינו", "נצחתכם", "נתנו", "לו", "רשות", "והלך", "ודן", "עמהן"]
def paragraph12 : List String := ["אמר", "להן", "מהיכן", "אתם", "מביאין", "ראייה", "אמרו", "לו", "מן", "התורה", "אמר", "להן", "אף", "אני", "לא", "אביא", "לכם", "ראייה", "אלא", "מן", "התורה", "שנאמר", "(שמות", "יב,", "מ)", "ומושב", "בני", "ישראל", "אשר", "ישבו", "במצרים", "שלשים", "שנה", "וארבע", "מאות", "שנה", "תנו", "לנו", "שכר", "עבודה", "של", "ששים", "ריבוא", "ששיעבדתם", "במצרים", "שלשים", "שנה", "וארבע", "מאות", "שנה"]
def paragraph13 : List String := ["אמר", "להן", "אלכסנדרוס", "מוקדון", "החזירו", "לו", "תשובה", "אמרו", "לו", "תנו", "לנו", "זמן", "שלשה", "ימים", "נתן", "להם", "זמן", "בדקו", "ולא", "מצאו", "תשובה", "מיד", "הניחו", "שדותיהן", "כשהן", "זרועות", "וכרמיהן", "כשהן", "נטועות", "וברחו", "ואותה", "שנה", "שביעית", "היתה"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev manYears (workers years : Nat) : Nat := workers * years
abbrev fled (answerFound : Bool) (days : Nat) : Bool := !answerFound && decide (days ≥ 3)

def inPassage (p : Person) : Bool :=
  if p = «gevia-ben-pesisa» then decide ((words.drop 1).take 3 = ["גביהא", "בן", "פסיסא"]) else
  if p = «alexander» then decide ((words.drop 88).take 2 = ["אלכסנדרוס", "מוקדון"]) else
  false

theorem textualCase  :
    (inPassage «gevia-ben-pesisa» = true ∧
     inPassage «alexander» = true ∧
     (words.drop 61).take 3 = ["ומושב", "בני", "ישראל"]) ∧
    (manYears 600000 430 = 258000000) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «gevia-ben-pesisa» = true ∧
     inPassage «alexander» = true ∧
     (words.drop 95).take 5 = ["תנו", "לנו", "זמן", "שלשה", "ימים"]) ∧
    (fled false 3 = true ∧ fled true 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GevihaAndTheEgyptiansClaim
