import VerifiedTalmud.Catalog
/-! 105b:1–3, 105b:5, 105b:9. Rabbi Shimon supplies the conditional purification case. Model the two permissible windows by lengths from the same starting point. The intersection ends at the stricter limit, even if the peace offering would last longer. Isolate the response about shortening permissible consumption. With no such loss the test passes even outside the exceptional need to restore a person’s eligibility. In Rav Pappa’s exchange with Abaye, compare requiring both components to Rabbi Shimon’s acceptance after the fact in the reply. This arithmetic checks volume only and isolates the one-sided counterexample. -/
namespace Talmud.ConditionalOfferingsAndOneHandful
open Catalog

def paragraph1 : List String := ["עמו", "ואומר", "אם", "מצורע", "הוא", "זהו", "אשמו", "וזה", "לוגו", "ואם", "לאו", "אשם", "זה", "יהא", "שלמי", "נדבה"]
def paragraph2 : List String := ["ואותו", "אשם", "טעון", "שחיטה", "בצפון", "ומתן", "בהונות", "וסמיכה", "ונסכים", "ותנופת", "חזה", "ושוק", "ונאכל", "לזכרי", "כהונה", "ליום", "ולילה"]
def paragraph3 : List String := ["ואף", "על", "גב", "דקא", "מפריק", "מר", "בשחיטת", "קדשים"]
def paragraph5 : List String := ["הני", "מילי", "גבי", "שלמים", "דקא", "ממעט", "באכילתן", "דהוו", "להו", "קדשים", "לבית", "הפסול", "אבל", "מנחות", "אפילו", "לכתחילה"]
def paragraph9 : List String := ["והא", "בעי", "מיקמץ", "חד", "קומץ", "מחלות"]
def context105ap22 : List String := ["דתניא", "רבי", "שמעון", "אומר", "למחרת", "מביא", "אשמו", "ולוגו"]
def context105bp6 : List String := ["אמר", "ליה", "רב", "פפא", "לאביי", "רבי", "שמעון", "דאמר", "מחצה", "חלות", "ומחצה", "רקיקין", "יביא", "הא", "קא", "מייתי", "עשרון", "אחד", "משני", "עשרון", "ולוג", "אחד", "משני", "לוגין"]
def context105bp4 : List String := ["אימר", "דאמר", "רבי", "שמעון", "מייתי", "ומתני", "לכתחילה", "לתקוני", "גברא", "אבל", "בעלמא", "דיעבד", "אין", "לכתחילה", "לא"]
def context105bp8 : List String := ["ומיקמץ", "היכי", "קמץ", "דמתני", "ואמר", "אי", "חלות", "לחודייהו", "ורקיקין", "לחודייהו", "אמרי", "דקא", "קמיצנא", "מחלות", "ליהוי", "אחלות", "דקא", "קמיצנא", "מרקיקין", "ליהוי", "ארקיקין", "אי", "מחצה", "רקיקין", "ומחצה", "חלות", "אמרי", "דקא", "קמיצנא", "מחלות", "ליהוי", "אמחצה", "חלות", "ומחצה", "רקיקין", "ודקא", "קמיצנא", "מרקיקין", "ליהוו", "אמחצה", "רקיקין", "ומחצה", "חלות"]
def context106ap1 : List String := ["ומרקיקין", "וקא", "קמיץ", "מחלות", "ארקיקין", "ומרקיקין", "אחלות"]
def context106ap2 : List String := ["שמעינן", "ליה", "לרבי", "שמעון", "דאמר", "אם", "קמץ", "ועלה", "בידו", "מאחד", "על", "שניהם", "יצא"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph5 ++ paragraph9

def applicable (neededForPerson shortensEating : Bool) :=
  neededForPerson || !shortensEating
def mixedHandful (cakes wafers : Nat) := cakes + wafers

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context105ap22.drop 2).take 6 = ["שמעון", "אומר", "למחרת", "מביא", "אשמו", "ולוגו"]) else
  if p = «abaye» then decide ((context105bp6.drop 4).take 1 = ["לאביי"]) else
  if p = «rav-pappa» then decide ((context105bp6.drop 2).take 2 = ["רב", "פפא"]) else
  false

theorem precautions (a b : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (context105bp4.drop 7).take 2 = ["לתקוני", "גברא"] ∧
     (words.drop 9).take 7 = ["ואם", "לאו", "אשם", "זה", "יהא", "שלמי", "נדבה"] ∧
     (words.drop 28).take 5 = ["ונאכל", "לזכרי", "כהונה", "ליום", "ולילה"] ∧
     (words.drop 33).take 8 = ["ואף", "על", "גב", "דקא", "מפריק", "מר", "בשחיטת", "קדשים"]) ∧
    (a ≤ b → min a b = a ∧ b - min a b = b - a) := by
  refine ⟨by decide, ?_⟩
  omega

theorem meal (short : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 45).take 3 = ["דקא", "ממעט", "באכילתן"] ∧
     (words.drop 53).take 4 = ["אבל", "מנחות", "אפילו", "לכתחילה"]) ∧
    (applicable false short ≠ applicable true short ↔ short = true) := by
  refine ⟨by decide, ?_⟩
  cases short <;> decide

theorem handful (v : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rav-pappa» = true ∧
     (context105bp8.drop 21).take 6 = ["אי", "מחצה", "רקיקין", "ומחצה", "חלות", "אמרי"] ∧
     (context106ap1.drop 0).take 5 = ["ומרקיקין", "וקא", "קמיץ", "מחלות", "ארקיקין"] ∧
     (context106ap2.drop 5).take 8 = ["אם", "קמץ", "ועלה", "בידו", "מאחד", "על", "שניהם", "יצא"] ∧
     (words.drop 57).take 6 = ["והא", "בעי", "מיקמץ", "חד", "קומץ", "מחלות"]) ∧
    (0 < v → mixedHandful v 0 = v ∧ ¬(0 < v ∧ 0 < (0 : Nat))) := by
  refine ⟨by decide, ?_⟩
  unfold mixedHandful
  omega

end Talmud.ConditionalOfferingsAndOneHandful
