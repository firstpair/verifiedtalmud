import VerifiedTalmud.Catalog
/-! 93b:2. TEXT The six recipients in the exposition of Ruth and the six two-word expressions concerning David. Preserve the other recipients in Hebrew without guessing additional catalog entries. -/
namespace Talmud.SixBlessings
open Catalog

def verse : List String := ["וכי", "דרכה", "של", "אשה", "ליטול", "שש", "סאין", "אלא", "רמז", "[רמז]", "לה", "שעתידין", "ששה", "בנים", "לצאת", "ממנה", "שמתברכין", "בשש", "[שש]", "ברכות", "ואלו", "הן", "דוד", "ומשיח", "דניאל", "חנניה", "מישאל", "ועזריה", "דוד", "דכתיב", "(שמואל", "א", "טז,", "יח)", "ויען", "אחד", "מהנערים", "ויאמר", "הנה", "ראיתי", "בן", "לישי", "בית", "הלחמי", "יודע", "נגן", "וגבור", "חיל", "ואיש", "מלחמה", "ונבון", "דבר", "ואיש", "תואר", "וה'", "עמו", "וגו'"]

def recipients := (verse.drop 22).take 6
def descriptions := (verse.drop 44).take 12
def names (p : Person) (i : Nat) := (p = «king-david» ∧ recipients[i]? = some "דוד") ∨
  (p = «daniel» ∧ recipients[i]? = some "דניאל")

theorem recipientsDistinct : recipients.Nodup ∧ recipients.length = 6 := by decide

theorem positions : names «king-david» 0 ∧ names «daniel» 2 ∧ verse[28]? = recipients[0]? := by
  unfold names; decide

theorem phrases : descriptions = ["יודע","נגן","וגבור","חיל","ואיש","מלחמה","ונבון","דבר",
    "ואיש","תואר","וה'","עמו"] ∧ descriptions.length = 2 * recipients.length := by decide

theorem pairs (a b : Nat) (r : a < recipients.length) (s : b < recipients.length) :
    2*a+1 < descriptions.length ∧ 2*b+1 < descriptions.length ∧ (2*a+1 = 2*b+1 ↔ a = b) := by
  rw [phrases.2]
  omega

end Talmud.SixBlessings
