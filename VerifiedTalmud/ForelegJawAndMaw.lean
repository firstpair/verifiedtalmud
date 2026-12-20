import VerifiedTalmud.Catalog
/-! 134b:13, 134b:14, 134b:18–19, 134b:20, 134b:21, 134b:24. Represent the other priests’ support by an addition to existing means. For any chosen target the truncated shortfall is the least adequate addition. The text does not set a monetary figure. The first uses the counterpart of the foreleg, Rabbi Yehuda supplies a different terminal landmark. Measure from a common starting joint along the limb without assigning either endpoint a numerical value. Record the hand holding the spear, the prayer, and the belly as separate allusions. The three associations are one-to-one in this interpretation. Follow the teaching in order from right thigh through sacred foreleg to ordinary foreleg. Removing either link leaves the last conclusion unsupported by this chain. In the first reconciliation the disagreement about a higher cut, including the testimony of Rabbi Ḥanina ben Antigonos, can shift the description of the slaughter area. A fixed boundary then gives opposite allocations when the area changes sides. Assign the words “with it” to the animal. In this reading the slaughter area stays with the owner and the two rules need no difference of authorities. -/
namespace Talmud.ForelegJawAndMaw
open Catalog

def paragraph13 : List String := ["אחרים", "אומרים", "מנין", "שאם", "אין", "לו", "שאחיו", "הכהנים", "מגדלין", "אותו", "תלמוד", "לומר", "והכהן", "הגדול", "מאחיו", "גדלהו", "משל", "אחיו:"]
def paragraph14 : List String := ["מתני׳", "איזהו", "הזרוע", "מן", "הפרק", "של", "ארכובה", "עד", "כף", "של", "יד", "והוא", "של", "נזיר", "וכנגדו", "ברגל", "שוק", "ר'", "יהודה", "אומר", "שוק", "מן", "הפרק", "של", "ארכובה", "עד", "סובך", "של", "רגל", "אי", "זהו", "לחי", "מן", "הפרק", "של", "לחי", "עד", "פיקה", "של", "גרגרת:"]
def paragraph18 : List String := ["דורשי", "חמורות", "היו", "אומרים", "הזרוע", "כנגד", "היד", "וכן", "הוא", "אומר", "(במדבר", "כה,", "ז)", "ויקח", "רומח", "בידו"]
def paragraph19 : List String := ["ולחיים", "כנגד", "תפלה", "וכן", "הוא", "אומר", "(תהלים", "קו,", "ל)", "ויעמוד", "פנחס", "ויפלל", "קבה", "כמשמעה", "וכן", "הוא", "אומר", "(במדבר", "כה,", "ח)", "ואת", "האשה", "אל", "קבתה"]
def paragraph20 : List String := ["ותנא", "מייתי", "לה", "מהכא", "(ויקרא", "ז,", "לב)", "שוק", "הימין", "אין", "לי", "אלא", "שוק", "הימין", "זרוע", "מוקדשין", "מנין", "ת\"ל", "(ויקרא", "ז,", "יד)", "תרומה", "זרוע", "חולין", "מנין", "ת\"ל", "תתנו:"]
def paragraph21 : List String := ["איזהו", "לחי", "מן", "הפרק", "של", "לחי", "ועד", "פיקה", "של", "גרגרת:", "והתניא", "נוטלה", "ובית", "שחיטה", "עמה"]
def paragraph24 : List String := ["איבעית", "אימא", "הא", "והא", "רבנן", "ומאי", "עמה", "עמה", "דבהמה:"]
def context134bp22 : List String := ["לא", "קשיא", "הא", "רבנן", "והא", "רבי", "חנינא", "בן", "אנטיגנוס"]
def context134bp12 : List String := ["ואיבעית", "אימא", "אדם", "חשוב", "שאני", "דתניא", "(ויקרא", "כא,", "י)", "והכהן", "הגדול", "מאחיו", "שיהא", "גדול", "מאחיו", "בנוי", "בחכמה", "ובעושר"]
def context134bp23 : List String := ["דתניא", "מוגרמת", "פסולה", "העיד", "רבי", "חנינא", "בן", "אנטיגנוס", "על", "מוגרמת", "שהיא", "כשרה"]
def words : List String := paragraph13 ++ paragraph14 ++ paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21 ++ paragraph24

inductive Gift where
  | foreleg | jaw | maw
  deriving DecidableEq
inductive Image where
  | hand | prayer | belly
  deriving DecidableEq
open Gift Image
def sign : Gift → Image
 | foreleg => hand
 | jaw => prayer
 | maw => belly
def rightProof (thigh linkOne linkTwo : Bool) := (thigh, thigh && linkOne, thigh && linkOne && linkTwo)
def delivered (withGift : Bool) := (withGift, !withGift)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 36).take 3 = ["יהודה", "אומר", "שוק"]) else
  if p = «pinchas» then decide ((words.drop 83).take 3 = ["ויעמוד", "פנחס", "ויפלל"]) else
  if p = «rabbi-hanina-b-antigonos» then decide ((context134bp22.drop 5).take 4 = ["רבי", "חנינא", "בן", "אנטיגנוס"]) else
  false

theorem enrichment (means target help : Nat) :
    ((context134bp12.drop 15).take 3 = ["בנוי", "בחכמה", "ובעושר"] ∧
     (words.drop 3).take 7 = ["שאם", "אין", "לו", "שאחיו", "הכהנים", "מגדלין", "אותו"] ∧
     (words.drop 15).take 3 = ["גדלהו", "משל", "אחיו:"]) ∧
    ((target ≤ means + help ↔ target - means ≤ help) ∧ target ≤ means + (target - means)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem landmarks (s a b : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 21).take 8 = ["מן", "הפרק", "של", "ארכובה", "עד", "כף", "של", "יד"] ∧
     (words.drop 38).take 9 = ["שוק", "מן", "הפרק", "של", "ארכובה", "עד", "סובך", "של", "רגל"]) ∧
    (s ≤ a → s ≤ b → (a-s = b-s ↔ a=b)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem correspondences (a b : Gift) :
    (inPassage «pinchas» = true ∧
     (words.drop 62).take 3 = ["הזרוע", "כנגד", "היד"] ∧
     (words.drop 74).take 3 = ["ולחיים", "כנגד", "תפלה"] ∧
     (words.drop 83).take 5 = ["ויעמוד", "פנחס", "ויפלל", "קבה", "כמשמעה"]) ∧
    ([foreleg,jaw,maw].map sign = [hand,prayer,belly] ∧ (sign a = sign b ↔ a=b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem onRight (a b : Bool) :
    ((words.drop 105).take 2 = ["שוק", "הימין"] ∧
     (words.drop 112).take 3 = ["זרוע", "מוקדשין", "מנין"] ∧
     (words.drop 120).take 3 = ["זרוע", "חולין", "מנין"]) ∧
    ((rightProof true a b).2.2 = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem cut (inside : Bool) :
    (inPassage «rabbi-hanina-b-antigonos» = true ∧
     (context134bp23.drop 8).take 4 = ["על", "מוגרמת", "שהיא", "כשרה"] ∧
     (words.drop 135).take 5 = ["והתניא", "נוטלה", "ובית", "שחיטה", "עמה"]) ∧
    (delivered inside ≠ delivered (!inside) ∧ (delivered inside).1 = inside) := by
  refine ⟨by decide, ?_⟩
  cases inside <;> decide

theorem pronoun :
    ((words.drop 142).take 7 = ["הא", "והא", "רבנן", "ומאי", "עמה", "עמה", "דבהמה:"]) ∧
    (delivered false = (false,true) ∧ delivered true ≠ delivered false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ForelegJawAndMaw
