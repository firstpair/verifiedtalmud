import VerifiedTalmud.Catalog
/-! 3b:1, 3b:2–3, 3b:4, 3b:6, 3b:9–11, 3b:12. Zero whole perutot models the subminimum case possible in exchange. The consent premise for monetary betrothal excludes it. Restrict the choice to a bill of divorce and ḥalitza for a wife and a bound widow. The textual restriction supplies the counterexample. Distinguish the existence of payment from the father’s entitlement. Payment alone leaves open an independent right in the daughter. Treat the father who accepts her betrothal as the holder, without an independent right to collect in the daughter. In the discussion of Rav Huna’s separate proof, test for ordinary monetary liability free of the father’s own injury. Each proposed parallel lacks one condition. Read on to the comparable departure. Match the holder who gives up authority, and the proposed recipient changes when the exiting party herself is substituted. -/
namespace Talmud.MoneyAndTheDaughtersHand
open Catalog

def paragraph1 : List String := ["לא", "מקניא", "נפשה"]
def paragraph2 : List String := ["מניינא", "דסיפא", "למעוטי", "מאי", "למעוטי", "חליצה", "סד\"א", "תיתי", "בק\"ו", "מיבמה", "מה", "יבמה", "שאינה", "יוצאה", "בגט", "יוצאה", "בחליצה", "זו", "שיוצאה", "בגט", "אינו", "דין", "שיוצאה", "בחליצה", "קמ\"ל"]
def paragraph3 : List String := ["ואימא", "ה\"נ", "אמר", "קרא", "(דברים", "כד,", "א)", "ספר", "כריתות", "ספר", "כורתה", "ואין", "דבר", "אחר", "כורתה:"]
def paragraph4 : List String := ["בכסף:", "מנ\"ל", "ותו", "הא", "דתנן", "האב", "זכאי", "בבתו", "בקדושיה", "בכסף", "בשטר", "ובביאה", "מנלן", "דמיקניא", "בכסף", "וכסף", "דאבוה", "הוא"]
def paragraph6 : List String := ["ואימא", "לדידה", "הכי", "השתא", "אביה", "מקבל", "קידושיה", "דכתיב", "(דברים", "כב,", "טז)", "את", "בתי", "נתתי", "לאיש", "הזה", "ואיהי", "שקלה", "כספא"]
def paragraph9 : List String := ["אלא", "בהפרת", "נדרים", "הוא", "דכתיב", "ה\"נ", "בהפרת", "נדרים", "הוא", "דכתיב", "וכ\"ת", "נילף", "מיניה", "ממונא", "מאיסורא", "לא", "ילפינן"]
def paragraph10 : List String := ["וכי", "תימא", "נילף", "מקנסא", "ממונא", "מקנסא", "לא", "ילפינן"]
def paragraph11 : List String := ["וכ\"ת", "נילף", "מבושת", "ופגם", "שאני", "בושת", "ופגם", "דאבוה", "שייך", "בגוייהו"]
def paragraph12 : List String := ["אלא", "מסתברא", "דכי", "קא", "ממעט"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph6 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
def context3ap7 : List String := ["ואימא", "הכי", "נמי", "חליפין", "איתנהו", "בפחות", "משוה", "פרוטה", "ואשה", "בפחות", "משוה", "פרוטה"]
def context3bp5 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "דאמר", "קרא", "(שמות", "כא,", "יא)", "ויצאה", "חנם", "אין", "כסף", "אין", "כסף", "לאדון", "זה", "אבל", "יש", "כסף", "לאדון", "אחר", "ומאן", "ניהו", "אב"]
def context3bp8 : List String := ["ואלא", "הא", "דאמר", "רב", "הונא", "אמר", "רב", "מנין", "שמעשה", "הבת", "לאב", "שנאמר", "(שמות", "כא,", "ז)", "וכי", "ימכור", "איש", "את", "בתו", "לאמה", "מה", "אמה", "מעשה", "ידיה", "לרבה", "אף", "בת", "נמי", "מעשה", "ידיה", "לאביה", "תיפוק", "ליה", "מבנעוריה", "בית", "אביה"]
def context4ap1 : List String := ["יציאה", "דכוותה", "קא", "ממעט"]
def worth (prutot : Nat) := decide (0 < prutot)
def endsUnion (ordinary document : Bool) := ordinary == document
def receives (holder independentRight : Bool) := holder && !independentRight
def transfer (monetary ordinary independent : Bool) := monetary && ordinary && independent
def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context3bp5.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((context3bp5.drop 3).take 4 = ["אמר", "רב", "דאמר", "קרא"]) else
  if p = «rav-huna» then decide ((context3bp8.drop 2).take 3 = ["דאמר", "רב", "הונא"]) else
  false

theorem exchange  :
    ((words.drop 0).take 3 = ["לא", "מקניא", "נפשה"]) ∧
    (((context3ap7.drop 3).take 5 = ["חליפין", "איתנהו", "בפחות", "משוה", "פרוטה"]) ∧ (worth 0 = false ∧ worth 1 = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem document  :
    ((words.drop 7).take 2 = ["למעוטי", "חליצה"] ∧
     (words.drop 37).take 2 = ["ספר", "כורתה"]) ∧
    (endsUnion false false = true ∧ endsUnion true true = true ∧ endsUnion true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem twoQuestions  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 56).take 5 = ["דמיקניא", "בכסף", "וכסף", "דאבוה", "הוא"]) ∧
    (receives true false ≠ receives true true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem fatherTakes  :
    ((words.drop 65).take 3 = ["אביה", "מקבל", "קידושיה"]) ∧
    (receives true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem threeBarriers  :
    (inPassage «rav-huna» = true ∧
     (words.drop 93).take 4 = ["ממונא", "מאיסורא", "לא", "ילפינן"] ∧
     (words.drop 101).take 4 = ["ממונא", "מקנסא", "לא", "ילפינן"] ∧
     (words.drop 109).take 3 = ["שאני", "בושת", "ופגם"]) ∧
    (transfer false true true = false ∧ transfer true false true = false ∧ transfer true true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem likeExit  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 115).take 5 = ["אלא", "מסתברא", "דכי", "קא", "ממעט"]) ∧
    (((context4ap1.drop 0).take 4 = ["יציאה", "דכוותה", "קא", "ממעט"]) ∧ (receives true false ≠ receives false false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MoneyAndTheDaughtersHand
