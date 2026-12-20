import VerifiedTalmud.Catalog
/-! 11b:1–2, 11b:3–4, 11b:10, 11b:17–19, 11b:20–21. For the espoused maidservant keep the other required conditions fixed. The two compared acts each lack a different requirement. Neither establishes liability, even though completing an ordinary act could. The atypical case still lacks the required mode even if awake and intentional. The comparison with sleep concerns the result, with no equation of mental states. Compare a two-witness threshold with the alternative allowing one uncontradicted witness. The difference occurs at one witness only. Take silence and express denial as the two replies. A single report creates this obligation exactly when uncontradicted. Two witnesses facing a denial are outside this rule. Accept the argument that two uncontested witnesses already suffice. The continuation identifies the smallest remaining positive count. -/
namespace Talmud.PreservingTheBaraitaAndReadingThePlural
open Catalog

def paragraph1 : List String := ["איפכא", "איבעי", "ליה", "למיתני"]
def paragraph2 : List String := ["א\"ל", "איסמייה", "א\"ל", "לא", "הכי", "קתני", "עשו", "גומר", "שלא", "כדרכה", "בשפחה", "חרופה", "דלא", "מיחייבי", "כמערה", "כדרכה", "(ויקרא", "יט,", "כ)", "דשכבת", "זרע", "כתיב"]
def paragraph3 : List String := ["מתכוין", "שלא", "כדרכה", "בשפחה", "דפטורין", "כאינו", "מתכוין", "דשכבת", "זרע", "כתיב", "ניעור", "שלא", "כדרכה", "בשפחה", "דפטורין", "כישן", "מ\"ט", "דשכבת", "זרע", "כתיב"]
def paragraph4 : List String := ["נמצא", "מתכוין", "והמערה", "בשפחה", "כשאין", "מתכוין", "בכל", "עריות", "ישן", "כדרכה", "כישן", "דעריות", "נמצא", "ניעור", "שלא", "כדרכה", "בשפחה", "כישן", "דכל", "עריות:"]
def paragraph10 : List String := ["גמ׳", "קתני", "אמרו", "לו", "אכלת", "חלב", "מביא", "חטאת", "אמרו", "כמה", "הויין", "תרין", "והוא", "מה", "אמר", "להון", "אלימא", "דשתיק", "ולא", "קמכחיש", "להו", "אלא", "שתיקה", "דתרין", "הוא", "דמביא", "חטאת", "על", "שתיקה", "דחד", "לא"]
def paragraph17 : List String := ["והוא", "מאי", "קאמר", "אלימא", "דקא", "מכחיש", "ליה", "מי", "מייתי", "והא", "קתני", "מציעתא", "עד", "אחד", "אומר", "אכל", "והוא", "אומר", "לא", "אכלתי", "פטור"]
def paragraph18 : List String := ["אלא", "דשתיק", "ממציעתא", "שמע", "מינה", "עד", "אחד", "אומר", "כו'", "טעמא", "דקא", "מכחיש", "ליה", "אבל", "שתק", "מישתק", "חייב"]
def paragraph19 : List String := ["לעולם", "דלא", "מכחיש", "ליה", "והכי", "קתני", "אמרו", "לו", "אכלת", "חלב", "מביא", "חטאת", "במה", "דברים", "אמורים", "דשתיק", "אבל", "מכחיש", "ליה", "פטור"]
def paragraph20 : List String := ["ומדאורייתא", "מנלן", "דלא", "מכחיש", "ליה", "חייב", "דת\"ר", "(ויקרא", "ד,", "כג)", "או", "הודע", "אליו", "חטאתו", "ולא", "שיודיעוהו", "אחרים", "יכול", "אפילו", "אין", "מכחישן", "תלמוד", "לומר", "או", "הודע", "אליו", "מכל", "מקום"]
def paragraph21 : List String := ["במאי", "עסקינן", "אלימא", "בתרין", "תרין", "ואין", "מכחישן", "קרא", "בעי"]
def context11ap19 : List String := ["תני", "תנא", "קמיה", "דרב", "ששת", "עשו", "גומר", "כמערה", "מתכוין", "כשאין", "מתכוין", "כדרכה", "כשלא", "כדרכה", "ניעור", "כישן"]
def context11ap20 : List String := ["א\"ל", "מאי", "קאמרת", "אי", "בשפחה", "חרופה", "קתני", "אמאי", "עשו", "גומר", "כמערה", "גומר", "בשפחה", "חרופה", "מיחייב", "מערה", "לא", "מיחייב", "ותו", "מתכוין", "כשאינו", "מתכוין", "אי", "מכוונה", "מיחייבא", "אי", "לא", "לא", "מיחייבא"]
def context11ap21 : List String := ["וכדרכה", "כשלא", "כדרכה", "נמי", "כדרכה", "בשפחה", "חרופה", "מיחייב", "ושלא", "כדרכה", "לא", "מיחייב", "מאי", "טעמא", "(ויקרא", "יט,", "כ)", "שכבת", "זרע", "כתיב", "ומאי", "ניעור", "כישן"]
def context11ap22 : List String := ["ואי", "בשאר", "עריות", "קא", "תני", "עשו", "גומר", "כמערה"]
def context11bp11 : List String := ["אימא", "מציעתא", "עד", "אומר", "אכל", "והוא", "אומר", "לא", "אכלתי", "טעמא", "דמכחיש", "ליה", "אבל", "שתיק", "מיחייב", "וכ\"ש", "תרי"]
def context11bp16 : List String := ["מכלל", "דרישא", "ברשות", "ב\"ד", "ובעד", "אחד", "אלמא", "גבי", "עד", "אחד", "קתני", "אמרו", "והכא", "נמי", "דקתני", "אמרו", "לו", "משמע", "אפילו", "עד", "אחד"]
def context12ap1 : List String := ["אלא", "לאו", "בחד", "וקתני", "כי", "אין", "מכחישן", "מהימן", "שמע", "מינה:"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph10 ++ paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21

def qualifying (complete usual deliberate awake : Bool) :=
  complete && usual && deliberate && awake
abbrev uncontested (n : Nat) (denied : Bool) := 0 < n ∧ denied = false

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((context11ap19.drop 3).take 2 = ["דרב", "ששת"]) else
  false

theorem retained (d a : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (context11ap20.drop 11).take 7 = ["גומר", "בשפחה", "חרופה", "מיחייב", "מערה", "לא", "מיחייב"] ∧
     (context11ap21.drop 4).take 8 = ["כדרכה", "בשפחה", "חרופה", "מיחייב", "ושלא", "כדרכה", "לא", "מיחייב"] ∧
     (context11ap22.drop 0).take 8 = ["ואי", "בשאר", "עריות", "קא", "תני", "עשו", "גומר", "כמערה"] ∧
     (words.drop 0).take 4 = ["איפכא", "איבעי", "ליה", "למיתני"] ∧
     (words.drop 4).take 4 = ["א\"ל", "איסמייה", "א\"ל", "לא"] ∧
     (words.drop 10).take 10 = ["עשו", "גומר", "שלא", "כדרכה", "בשפחה", "חרופה", "דלא", "מיחייבי", "כמערה", "כדרכה"]) ∧
    (qualifying true false d a = qualifying false true d a ∧ (qualifying true true d a ≠ qualifying false true d a ↔ d = true ∧ a = true)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases a <;> decide

theorem twoMore (c u d : Bool) :
    ((words.drop 36).take 6 = ["ניעור", "שלא", "כדרכה", "בשפחה", "דפטורין", "כישן"] ∧
     (words.drop 58).take 8 = ["נמצא", "ניעור", "שלא", "כדרכה", "בשפחה", "כישן", "דכל", "עריות:"]) ∧
    (qualifying c false true true = qualifying c u d false ∧ qualifying c false true true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases u <;> cases d <;> decide

theorem plural (n : Nat) :
    ((context11bp11.drop 9).take 6 = ["טעמא", "דמכחיש", "ליה", "אבל", "שתיק", "מיחייב"] ∧
     (context11bp16.drop 17).take 4 = ["משמע", "אפילו", "עד", "אחד"] ∧
     (words.drop 74).take 4 = ["אמרו", "כמה", "הויין", "תרין"] ∧
     (words.drop 88).take 9 = ["שתיקה", "דתרין", "הוא", "דמביא", "חטאת", "על", "שתיקה", "דחד", "לא"]) ∧
    ((uncontested n false ∧ ¬ 2 ≤ n) ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  simp [uncontested] <;> omega

theorem oneWitness (d : Bool) :
    ((context11bp16.drop 17).take 4 = ["משמע", "אפילו", "עד", "אחד"] ∧
     (words.drop 109).take 9 = ["עד", "אחד", "אומר", "אכל", "והוא", "אומר", "לא", "אכלתי", "פטור"] ∧
     (words.drop 131).take 4 = ["אבל", "שתק", "מישתק", "חייב"] ∧
     (words.drop 147).take 8 = ["במה", "דברים", "אמורים", "דשתיק", "אבל", "מכחיש", "ליה", "פטור"]) ∧
    (uncontested 1 d ↔ d ≠ true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem verse (n : Nat) :
    ((context12ap1.drop 0).take 8 = ["אלא", "לאו", "בחד", "וקתני", "כי", "אין", "מכחישן", "מהימן"] ∧
     (words.drop 178).take 5 = ["או", "הודע", "אליו", "מכל", "מקום"] ∧
     (words.drop 187).take 5 = ["תרין", "ואין", "מכחישן", "קרא", "בעי"]) ∧
    ((uncontested n false ∧ ∀ m, uncontested m false → n ≤ m) ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  simp [uncontested]
  constructor
  · intro h
    have := h.2 1 (by decide)
    omega
  · intro h
    constructor
    · omega
    · intro m hm
      omega

end Talmud.PreservingTheBaraitaAndReadingThePlural
