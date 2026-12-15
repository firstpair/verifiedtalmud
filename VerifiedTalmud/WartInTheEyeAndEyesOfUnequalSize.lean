import VerifiedTalmud.Catalog
/-! 40b:9–11. When the difference is visible, but not when it is found only by measuring; Rabbi Yehuda's further blemish of the testicles was not accepted by the Sages. Rabbi Yehuda is taken to be Rabbi Yehuda bar Ilai. The first flag is visibility; the second that only measurement shows it. A wart in the eye is a blemish; on the body it is not, unless, as the Gemara later adds, it has a bone. The first flag is that the wart is in the eye; the second that it has a bone. -/
namespace Talmud.WartInTheEyeAndEyesOfUnequalSize
open Catalog

def paragraph9 : List String := ["מתני׳", "רבי", "חנינא", "בן", "אנטיגנוס", "אומר", "את", "שיבלת", "בעיניו", "ושנפגם", "עצם", "ידו", "ורגלו", "ושנפרק", "עצמו", "של", "פיו", "עינו", "אחת", "גדולה", "ואחת", "קטנה", "אזנו", "אחד", "גדולה", "ואחד", "קטנה", "במראה", "אבל", "לא", "במדה", "רבי", "יהודה", "אומר", "שתי", "ביציו", "אחת", "גדולה", "כשתים", "שבחבירתה", "ולא", "הודו", "לו", "חכמים:"]
def paragraph10 : List String := ["גמ׳", "למימרא", "דיבלת", "הוי", "מומא", "ורמינהו", "ואלו", "שאין", "שוחטין", "עליהן", "לא", "במקדש", "ולא", "במדינה", "בעל", "גרב", "ובעל", "יבלת"]
def paragraph11 : List String := ["ותסברא", "הא", "כתיבא", "(ויקרא", "כב", "כב)", "יבלת", "באורייתא", "אלא", "ל\"ק", "הא", "בגופו", "הא", "בעינו"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev blemishEye (visible measuredOnly : Bool) : Bool := visible && !measuredOnly
abbrev wartBlemish (inEye hasBone : Bool) : Bool := inEye || hasBone

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-antigonos» then decide ((words.drop 1).take 4 = ["רבי", "חנינא", "בן", "אנטיגנוס"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 31).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-hanina-b-antigonos» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 27).take 4 = ["במראה", "אבל", "לא", "במדה"]) ∧
    (blemishEye true false = true ∧ blemishEye v true = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-hanina-b-antigonos» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 72).take 4 = ["הא", "בגופו", "הא", "בעינו"]) ∧
    (wartBlemish true b = true ∧ wartBlemish false false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.WartInTheEyeAndEyesOfUnequalSize
