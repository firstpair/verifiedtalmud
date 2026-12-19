import VerifiedTalmud.Catalog
/-! 31b:1–2, 31b:3–4, 31b:5–8, 31b:9–13, 31b:20. The proposed inference looks to the permanence of the consequence. The two-witness reading blocks the inference to seclusion even though it has the lesser consequence. For this initial comparison count positive and opposing reports of equal weight. A tie or a negative majority leaves the ordeal in place. A positive majority blocks it. Later qualifications about order of arrival are separate. Use the restrictive pronoun to confine the exception to the final testimony after warning and seclusion. The comparison of davar supplies the ordinary case without those preliminaries. In the baraita’s convention the unqualified term denotes two. One unopposed witness is below that number, but meets the singular exception. The other conditions of the passage are assumed. In the specified mixed case, a qualified witness testifying first limits the opposing group to the weight of one. The next line distinguishes a case beginning otherwise. This comparison counts weight only. -/
namespace Talmud.AFirstWitnessAndAContradiction
open Catalog

def paragraph1 : List String := ["עדות", "אחרונה", "שאוסרתה", "איסור", "עולם", "הרי", "היא", "מתקיימת", "בעד", "אחד", "עדות", "הראשונה", "שאין", "אוסרתה", "איסור", "עולם", "אינו", "דין", "שתתקיים", "בעד", "אחד"]
def paragraph2 : List String := ["תלמוד", "לומר", "(דברים", "כד,", "א)", "כי", "מצא", "בה", "ערות", "דבר", "ולהלן", "הוא", "אומר", "(דברים", "יט,", "טו)", "על", "פי", "שנים", "עדים", "יקום", "דבר", "מה", "להלן", "על", "פי", "שנים", "אף", "כאן", "פי", "שנים"]
def paragraph3 : List String := ["עד", "אומר", "נטמאת", "ועד", "אומר", "לא", "נטמאת", "אשה", "אומרת", "נטמאת", "ואשה", "אומרת", "לא", "נטמאת", "היתה", "שותה"]
def paragraph4 : List String := ["אחד", "אומר", "נטמאת", "ושנים", "אומרים", "לא", "נטמאת", "היתה", "שותה", "שנים", "אומרים", "נטמאת", "ואחד", "אומר", "לא", "נטמאת", "לא", "היתה", "שותה"]
def paragraph5 : List String := ["גמ׳", "האי", "תלמוד", "לומר", "כי", "מצא", "בה", "ערות", "דבר", "ת\"ל"]
def paragraph6 : List String := ["בה", "בה", "ולא", "בקינוי", "בה", "ולא", "בסתירה", "מיבעי", "ליה"]
def paragraph7 : List String := ["הכי", "נמי", "קאמר", "תלמוד", "לומר", "בה", "בה", "ולא", "בקינוי", "בה", "ולא", "בסתירה"]
def paragraph8 : List String := ["וטומאה", "בעלמא", "בלא", "קינוי", "ובלא", "סתירה", "דלא", "מהימן", "עד", "אחד", "מנלן", "נאמר", "כאן", "דבר", "ונאמר", "להלן", "דבר", "מה", "להלן", "בשני", "עדים", "אף", "כאן", "בשני", "עדים"]
def paragraph9 : List String := ["עד", "אומר", "נטמאת", "טעמא", "דקא", "מכחיש", "ליה", "הא", "לא", "קא", "מכחיש", "ליה", "עד", "אחד", "מהימן"]
def paragraph10 : List String := ["מנהני", "מילי", "דתנו", "רבנן", "(במדבר", "ה,", "יג)", "ועד", "אין", "בה", "בשנים", "הכתוב", "מדבר"]
def paragraph11 : List String := ["אתה", "אומר", "בשנים", "או", "אינו", "אלא", "באחד", "תלמוד", "לומר", "(דברים", "יט,", "טו)", "לא", "יקום", "עד", "אחד", "באיש", "וגו'"]
def paragraph12 : List String := ["ממשמע", "שנאמר", "לא", "יקום", "עד", "איני", "יודע", "שהוא", "אחד", "מה", "תלמוד", "לומר", "אחד", "זה", "בנה", "אב", "כל", "מקום", "שנאמר", "עד", "הרי", "כאן", "שנים", "עד", "שיפרוט", "לך", "הכתוב", "אחד"]
def paragraph13 : List String := ["ואמר", "רחמנא", "תרי", "לית", "בה", "אלא", "חד", "והיא", "לא", "נתפשה", "אסורה"]
def paragraph20 : List String := ["ואיכא", "דאמרי", "כל", "היכא", "דאתא", "עד", "אחד", "כשר", "מעיקרא", "אפי'", "מאה", "נשים", "נמי", "כעד", "אחד", "דמיין"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph20
def context31ap20 : List String := ["קל", "וחומר", "לעדות", "הראשונה", "מעתה", "ומה", "אם"]
def context31bp19 : List String := ["אלא", "כולה", "בפסולי", "עדות", "ור'", "נחמיה", "היא", "דתניא", "רבי", "נחמיה", "אומר", "כל", "מקום", "שהאמינה", "תורה", "עד", "אחד", "הלך", "אחר", "רוב", "דעות", "ועשו", "שתי", "נשים", "באיש", "אחד", "כשני", "אנשים", "באיש", "אחד"]
def context32ap1 : List String := ["והכא", "במאי", "עסקינן", "כגון", "דאתאי", "אשה", "מעיקרא"]
inductive Stage where
  | warning | seclusion | final | ordinary
  deriving DecidableEq
def required (s : Stage) := if s == .final then 1 else 2
def drinks (positive negative : Nat) := decide (positive ≤ negative)
def number (singular : Bool) : Nat := if singular then 1 else 2
def laterWeight (firstQualified : Bool) (n : Nat) :=
  if firstQualified then min n 1 else n
def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((context31bp19.drop 8).take 3 = ["רבי", "נחמיה", "אומר"]) else
  false

theorem analogy  :
    ((words.drop 0).take 5 = ["עדות", "אחרונה", "שאוסרתה", "איסור", "עולם"] ∧
     (words.drop 10).take 6 = ["עדות", "הראשונה", "שאין", "אוסרתה", "איסור", "עולם"] ∧
     (words.drop 43).take 9 = ["מה", "להלן", "על", "פי", "שנים", "אף", "כאן", "פי", "שנים"]) ∧
    (((context31ap20.drop 0).take 4 = ["קל", "וחומר", "לעדות", "הראשונה"]) ∧ (required .final = 1 ∧ required .seclusion = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem opposition  :
    ((words.drop 52).take 7 = ["עד", "אומר", "נטמאת", "ועד", "אומר", "לא", "נטמאת"] ∧
     (words.drop 68).take 7 = ["אחד", "אומר", "נטמאת", "ושנים", "אומרים", "לא", "נטמאת"] ∧
     (words.drop 77).take 10 = ["שנים", "אומרים", "נטמאת", "ואחד", "אומר", "לא", "נטמאת", "לא", "היתה", "שותה"]) ∧
    (drinks 1 1 = true ∧ drinks 1 2 = true ∧ drinks 2 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem limitedException (s : Stage) :
    ((words.drop 88).take 8 = ["האי", "תלמוד", "לומר", "כי", "מצא", "בה", "ערות", "דבר"] ∧
     (words.drop 98).take 6 = ["בה", "ולא", "בקינוי", "בה", "ולא", "בסתירה"] ∧
     (words.drop 106).take 3 = ["הכי", "נמי", "קאמר"] ∧
     (words.drop 120).take 4 = ["בלא", "קינוי", "ובלא", "סתירה"] ∧
     (words.drop 135).take 8 = ["מה", "להלן", "בשני", "עדים", "אף", "כאן", "בשני", "עדים"]) ∧
    (required s = 1 ↔ s = .final) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem unopposed (explicitOne : Bool) :
    ((words.drop 150).take 8 = ["הא", "לא", "קא", "מכחיש", "ליה", "עד", "אחד", "מהימן"] ∧
     (words.drop 165).take 6 = ["ועד", "אין", "בה", "בשנים", "הכתוב", "מדבר"] ∧
     (words.drop 183).take 5 = ["לא", "יקום", "עד", "אחד", "באיש"] ∧
     (words.drop 205).take 12 = ["כל", "מקום", "שנאמר", "עד", "הרי", "כאן", "שנים", "עד", "שיפרוט", "לך", "הכתוב", "אחד"] ∧
     (words.drop 219).take 5 = ["תרי", "לית", "בה", "אלא", "חד"]) ∧
    ((1 < number explicitOne ↔ explicitOne = false) ∧ required .final = number true) := by
  refine ⟨by decide, ?_⟩
  cases explicitOne <;> decide

theorem orderOfArrival (n : Nat) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 230).take 7 = ["כל", "היכא", "דאתא", "עד", "אחד", "כשר", "מעיקרא"] ∧
     (words.drop 238).take 6 = ["מאה", "נשים", "נמי", "כעד", "אחד", "דמיין"]) ∧
    (((context32ap1.drop 3).take 4 = ["כגון", "דאתאי", "אשה", "מעיקרא"]) ∧ (0 < n → laterWeight true n = 1 ∧ laterWeight false n = n)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [laterWeight] <;> omega

end Talmud.AFirstWitnessAndAContradiction
