import VerifiedTalmud.Catalog
/-! 48b:1–2, 48b:3–4, 48b:5, 48b:6–8, 48b:14. Close the ordinary kin exception under the proposed comparison. For both kin and strangers the model then allows the unattended burial case. An ordinary priest can become impure for his father. A high priest cannot on that basis. They differ for ordinary kin where the separate burial exception does not apply. In this resolution father rules out ordinary kin, brother supplies the burial exception and mother supports Rabbi Yehuda HaNasi’s verbal analogy. Assign one distinct term per job. The subsequent account allocates them differently. For someone going to perform the stated Passover or circumcision duty, ordinary family news alone does not divert him. The unattended body is the operative exception. After the discussion of Rabbi Akiva and Rabbi Yishmael, vary the proposed limit based on the greater sanction for missed positive duties. The final answer rejects that additional limit. -/
namespace Talmud.FourKinTermsAndAnUnattendedBody
open Catalog

def paragraph1 : List String := ["הא", "מה", "ת\"ל", "לאביו", "ולאמו", "לאביו", "ולאמו", "הוא", "דלא", "מיטמא", "אבל", "מיטמא", "הוא", "למת", "מצוה"]
def paragraph2 : List String := ["עד", "שלא", "יאמר", "יש", "לי", "בדין", "נאמרו", "כללות", "בכ\"ג", "ונאמרו", "כללות", "בנזיר", "מה", "כללות", "האמורות", "בכ\"ג", "לאביו", "אינו", "מיטמא", "אבל", "מיטמא", "למת", "מצוה", "אף", "כללות", "האמורות", "בנזיר", "לאביו", "אינו", "מיטמא", "אבל", "מיטמא", "למת", "מצוה"]
def paragraph3 : List String := ["או", "כלך", "לדרך", "זו", "נאמרו", "כללות", "בכהן", "הדיוט", "ונאמרו", "כללות", "בנזיר", "מה", "כללות", "האמורות", "בכהן", "הדיוט", "מיטמא", "לאביו", "אף", "כללות", "האמורות", "בנזיר", "מיטמא", "לאביו"]
def paragraph4 : List String := ["ת\"ל", "לאביו", "ולאמו", "לא", "יטמא", "הא", "למת", "מצוה", "מיטמא", "הא", "מיבעי", "ליה", "לומר", "שאין", "מיטמא", "לאביו"]
def paragraph5 : List String := ["אלא", "לאביו", "לומר", "שאין", "מיטמא", "לאביו", "לאחיו", "אינו", "מיטמא", "הא", "למת", "מצוה", "מיטמא", "ולאמו", "לגזרה", "שוה", "לכדרבי"]
def paragraph6 : List String := ["ולאחותו", "לכדתניא", "דתני'", "לאחותו", "מה", "ת\"ל"]
def paragraph7 : List String := ["הרי", "שהלך", "לשחוט", "את", "פסחו", "ולמול", "את", "בנו", "ושמע", "שמת", "לו", "מת", "יכול", "יטמא", "אמרת", "לא", "יטמא"]
def paragraph8 : List String := ["יכול", "לא", "יטמא", "למת", "מצוה", "ת\"ל", "לאחותו", "לאחותו", "הוא", "דאינו", "מיטמא", "הא", "למת", "מצוה", "מיטמא"]
def paragraph14 : List String := ["אחותו", "למה", "לי", "סלקא", "דעתך", "אמינא", "כי", "שרא", "רחמנא", "למת", "מצוה", "נזיר", "וכהן", "דאיסור", "לאוי", "הוא", "אבל", "מילה", "ופסח", "דכרת", "לא", "יטמא", "למת", "מצוה", "קמ\"ל"]
def context48bp11 : List String := ["ולרבי", "עקיבא", "גזירה", "שוה", "דרבי", "מנליה"]
def context48bp13 : List String := ["ולרבי", "ישמעאל", "כהן", "גדול", "והוא", "נזיר", "מנליה", "כיון", "דשרא", "רחמנא", "חד", "לאו", "גבי", "מת", "מצוה", "מה", "לי", "חד", "לאו", "מה", "לי", "תרין", "לאוין"]
def context48bp10 : List String := ["לאחיו", "שאם", "היה", "כ\"ג", "והוא", "נזיר", "לאחיו", "אינו", "מיטמא", "אבל", "מיטמא", "הוא", "למת", "מצוה", "לאחותו", "כדתניא", "הרי", "שהיה", "הולך", "לשחוט", "את", "פסחו", "ולמול", "את", "בנו", "כו'"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph14

def authorize (unattended kin kinPermission : Bool) :=
  unattended || (kin && kinPermission)
def limited (burial importantDuty : Bool) := burial && !importantDuty

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 102).take 4 = ["ולאמו", "לגזרה", "שוה", "לכדרבי"]) else
  if p = «rabbi-akiva» then decide ((context48bp11.drop 0).take 2 = ["ולרבי", "עקיבא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((context48bp13.drop 0).take 2 = ["ולרבי", "ישמעאל"]) else
  false

theorem highPriest (u k : Bool) :
    ((words.drop 10).take 5 = ["אבל", "מיטמא", "הוא", "למת", "מצוה"] ∧
     (words.drop 21).take 6 = ["נאמרו", "כללות", "בכ\"ג", "ונאמרו", "כללות", "בנזיר"]) ∧
    (authorize u k false = u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases k <;> decide

theorem otherAnalogy (u k : Bool) :
    ((words.drop 60).take 5 = ["מה", "כללות", "האמורות", "בכהן", "הדיוט"] ∧
     (words.drop 82).take 7 = ["הא", "מיבעי", "ליה", "לומר", "שאין", "מיטמא", "לאביו"]) ∧
    (authorize u k true ≠ authorize u k false ↔ u = false ∧ k = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases k <;> decide

theorem distribution (used freeTerms : Nat) :
    (inPassage «rabi» = true ∧
     (context48bp10.drop 6).take 8 = ["לאחיו", "אינו", "מיטמא", "אבל", "מיטמא", "הוא", "למת", "מצוה"] ∧
     (words.drop 90).take 8 = ["לאביו", "לומר", "שאין", "מיטמא", "לאביו", "לאחיו", "אינו", "מיטמא"] ∧
     (words.drop 102).take 4 = ["ולאמו", "לגזרה", "שוה", "לכדרבי"]) ∧
    (used = 3 → used + freeTerms = 4 → freeTerms = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem sister (u : Bool) :
    ((words.drop 106).take 2 = ["ולאחותו", "לכדתניא"] ∧
     (words.drop 114).take 6 = ["לשחוט", "את", "פסחו", "ולמול", "את", "בנו"] ∧
     (words.drop 136).take 8 = ["לאחותו", "הוא", "דאינו", "מיטמא", "הא", "למת", "מצוה", "מיטמא"]) ∧
    (authorize u true false ≠ limited u true ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem severity (u severe : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 160).take 9 = ["אבל", "מילה", "ופסח", "דכרת", "לא", "יטמא", "למת", "מצוה", "קמ\"ל"]) ∧
    (limited u severe ≠ u ↔ u = true ∧ severe = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases severe <;> decide

end Talmud.FourKinTermsAndAnUnattendedBody
