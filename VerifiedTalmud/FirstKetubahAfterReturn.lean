import VerifiedTalmud.Catalog
/-! 82b:1–2, 82b:3–4, 82b:5–6, 82b:8–9. Take the original levirate marriage as valid. Its effect continues after divorce for purposes of the former brother’s-wife prohibition. Assume the first estate is sufficient or absent. Moving liability to the second husband preserves the full amount in the latter case. Apply Shimon ben Shetaḥ’s comprehensive security rule even to an ordinary marriage carrying broad language. A restriction to a specified object still fails. In the stated remarriage without a new undertaking keep the original settlement, even though the surviving brother did not write it. -/
namespace Talmud.FirstKetubahAfterReturn
open Catalog

def paragraph1 : List String := ["מהו", "דתימא", "מצוה", "דרמא", "רחמנא", "עליה", "עבדה", "והשתא", "תיקום", "עליה", "באיסור", "אשת", "אח", "קא", "משמע", "לן"]
def paragraph2 : List String := ["ואימא", "הכי", "נמי", "אמר", "קרא", "(דברים", "כה,", "ה)", "ולקחה", "לו", "לאשה", "כיון", "שלקחה", "נעשית", "כאשתו:"]
def paragraph3 : List String := ["בלבד", "שתהא", "כתובתה", "על", "נכסי", "בעלה", "הראשון:", "מאי", "טעמא", "אשה", "הקנו", "לו", "מן", "השמים"]
def paragraph4 : List String := ["ואי", "לית", "לה", "מראשון", "אית", "לה", "משני", "כדי", "שלא", "תהא", "קלה", "בעיניו", "להוציאה:"]
def paragraph5 : List String := ["לא", "יאמר", "לה", "הרי", "כתובתיך:", "מאי", "וכן"]
def paragraph6 : List String := ["מהו", "דתימא", "התם", "הוא", "דלא", "כתב", "לה", "דקנאי", "ודקנינא", "אבל", "הכא", "דכתב", "לה", "דקנאי", "ודקנינא", "אימא", "סמכה", "דעתה", "קמ\"ל:"]
def paragraph8 : List String := ["החזירה", "הרי", "היא", "ככל", "הנשים", "ואין", "לה", "אלא", "כתובתה:", "החזירה", "מאי", "קא", "משמע", "לן", "תנינא", "המגרש", "את", "האשה", "ומחזירה", "על", "מנת", "כתובה", "ראשונה", "מחזירה"]
def paragraph9 : List String := ["מהו", "דתימא", "אשתו", "הוא", "דאיהו", "כתב", "לה", "כתובה", "מיניה", "אבל", "יבמתו", "דלא", "איהו", "כתב", "לה", "היכא", "דגרשה", "ואהדרה", "אימא", "כתובתה", "מיניה", "קא", "משמע", "לן:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph8 ++ paragraph9
def context82ap14 : List String := ["מחזירה", "פשיטא"]
def context82bp13 : List String := ["ועדיין", "כשכועס", "עליה", "אומר", "לה", "טלי", "כתובתיך", "וצאי", "עד", "שבא", "שמעון", "בן", "שטח", "ותיקן", "שיהא", "כותב", "לה", "כל", "נכסי", "אחראין", "לכתובתה:"]
def barred (brothersWife taken : Bool) := brothersWife && !taken
def secured (hasFirst : Bool) (due : Nat) := if hasFirst then (due,0) else (0,due)
def adequate (allAssets specificOnly : Bool) := allAssets && !specificOnly
def onReturn (first fresh : Nat) (renewed : Bool) := if renewed then fresh else first
def inPassage (p : Person) : Bool :=
  if p = «shimon-b-shetach» then decide ((context82bp13.drop 10).take 11 = ["שמעון", "בן", "שטח", "ותיקן", "שיהא", "כותב", "לה", "כל", "נכסי", "אחראין", "לכתובתה:"]) else
  false

theorem ordinaryWife  :
    ((words.drop 2).take 5 = ["מצוה", "דרמא", "רחמנא", "עליה", "עבדה"] ∧
     (words.drop 27).take 4 = ["כיון", "שלקחה", "נעשית", "כאשתו:"]) ∧
    (((context82ap14.drop 0).take 2 = ["מחזירה", "פשיטא"]) ∧ (barred true false = true ∧ barred true true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem fallback (n : Nat) :
    ((words.drop 34).take 4 = ["על", "נכסי", "בעלה", "הראשון:"] ∧
     (words.drop 49).take 3 = ["אית", "לה", "משני"]) ∧
    ((secured false n).2 = n ∧ (secured false n).2 = (secured true n).1) := by
  refine ⟨by decide, ?_⟩
  simp [secured]

theorem noEarmark  :
    (inPassage «shimon-b-shetach» = true ∧
     (words.drop 58).take 5 = ["לא", "יאמר", "לה", "הרי", "כתובתיך:"] ∧
     (words.drop 74).take 4 = ["אבל", "הכא", "דכתב", "לה"]) ∧
    (adequate true true = false ∧ adequate true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem firstAmount (old newAmount : Nat) :
    ((words.drop 103).take 5 = ["על", "מנת", "כתובה", "ראשונה", "מחזירה"] ∧
     (words.drop 118).take 5 = ["יבמתו", "דלא", "איהו", "כתב", "לה"]) ∧
    (onReturn old newAmount false = old) := by
  refine ⟨by decide, ?_⟩
  rfl

end Talmud.FirstKetubahAfterReturn
