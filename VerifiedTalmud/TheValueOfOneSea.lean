import VerifiedTalmud.Catalog
/-! 59a:4, 59a:5, 59a:6. Use the threshold raised against Rabbi Abba’s distinction about a possible release. Count only ordinary produce in the denominator specified by the mishna. An Israelite inheriting through a priestly maternal grandfather can own the priestly portion while needing to sell to a priest. Compute the difference from a seller with no claim to that portion, in units of value. For any positive value of the priestly portion, an owner by inheritance would collect more than the stated payment. This motivates the following distinction using Rabbi Natan’s teaching about seeking release from vows. -/
namespace Talmud.TheValueOfOneSea
open Catalog

def paragraph4 : List String := ["והרי", "תרומה", "דאי", "בעי", "מיתשיל", "עלה", "ובטלי", "ברוב", "דתנן", "סאה", "תרומה", "טמאה", "שנפלה", "לפחות", "ממאה", "חולין", "תרקב", "הא", "למאה", "תעלה", "אמרי", "בתרומה", "ביד", "כהן", "עסקינן", "דלא", "מצי", "מיתשיל", "עלה"]
def paragraph5 : List String := ["אי", "הכי", "אימא", "סיפא", "אם", "היתה", "טהורה", "תמכר", "לכהן", "אלא", "בישראל", "שנפלו", "לו", "מבית", "אבי", "אמו", "כהן", "עסקינן"]
def paragraph6 : List String := ["[והא]", "קתני", "סיפא", "תימכר", "לכהן", "חוץ", "מדמי", "אותה", "סאה"]
def context59ap3 : List String := ["אמר", "רבי", "אבא", "שאני", "קונמות", "הואיל", "ואי", "בעי", "מתשיל", "עלייהו", "הוו", "להו", "כדבר", "שיש", "לו", "מתירין", "ואין", "בטיל", "ברוב"]
def context59ap7 : List String := ["אלא", "אימא", "בשלמא", "קונמות", "מצוה", "לאיתשולי", "עליהן", "משום", "דרבי", "נתן", "דאמר", "רבי", "נתן", "כל", "הנודר", "כאילו", "בנה", "במה", "והמקיימו", "כאילו", "מקטיר", "עליה", "תרומה", "מאי", "מצוה", "לאיתשולי", "עלה"]
def words : List String := paragraph4 ++ paragraph5 ++ paragraph6

def lifts (ordinary : Nat) : Prop := 100 ≤ ordinary
def proceeds (ordinary sacred : Nat) (inherited : Bool) := ordinary + if inherited then sacred else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((context59ap3.drop 0).take 3 = ["אמר", "רבי", "אבא"]) else
  if p = «rabbi-natan-habavli» then decide ((context59ap7.drop 10).take 3 = ["דאמר", "רבי", "נתן"]) else
  false

theorem transition (n : Nat) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 9).take 11 = ["סאה", "תרומה", "טמאה", "שנפלה", "לפחות", "ממאה", "חולין", "תרקב", "הא", "למאה", "תעלה"]) ∧
    ((¬ lifts n ∧ lifts (n+1)) ↔ n = 99) := by
  refine ⟨by decide, ?_⟩
  unfold lifts
  omega

theorem heir (price sacred : Nat) :
    ((words.drop 33).take 5 = ["אם", "היתה", "טהורה", "תמכר", "לכהן"] ∧
     (words.drop 40).take 7 = ["שנפלו", "לו", "מבית", "אבי", "אמו", "כהן", "עסקינן"]) ∧
    (proceeds price sacred true - proceeds price sacred false = sacred) := by
  refine ⟨by decide, ?_⟩
  simp [proceeds]

theorem deduction (p s : Nat) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (context59ap7.drop 22).take 5 = ["תרומה", "מאי", "מצוה", "לאיתשולי", "עלה"] ∧
     (words.drop 50).take 6 = ["תימכר", "לכהן", "חוץ", "מדמי", "אותה", "סאה"]) ∧
    (0 < s ↔ proceeds p s false < proceeds p s true) := by
  refine ⟨by decide, ?_⟩
  simp [proceeds]

end Talmud.TheValueOfOneSea
