import VerifiedTalmud.Catalog
/-! 58a:1–2, 58a:10–11, 58a:12. Rava’s provisional answer and Reish Lakish’s condition about satisfying both rules distinguish scope from necessity. The later response takes inclusion as common ground. Model the need for an exception separately. Use the explicit local clause for a priest who must shave for purification. A local permission can hold even though the special prohibition makes this a poor general precedent. Follow the reply on the next side. The proposed precedent concerns a prohibition not applicable to everyone. Require general applicability before extending that local example. -/
namespace Talmud.SeparateSourcesForHeadAndBeard
open Catalog

def paragraph1 : List String := ["יכול", "אף", "מצורע", "כן", "ת\"ל", "ראשו", "ותניא", "אידך", "ראשו", "מה", "ת\"ל", "לפי", "שנאמר", "גבי", "נזיר", "(במדבר", "ו,", "ה)", "תער", "לא", "יעבור", "על", "ראשו", "יכול", "אף", "נזיר", "מצורע", "כן", "ת\"ל", "ראשו"]
def paragraph2 : List String := ["מאי", "לאו", "תנאי", "היא", "למ\"ד", "מנזיר", "קסבר", "הקפת", "כל", "הראש", "לא", "שמה", "הקפה", "וכי", "אתא", "קרא", "למידחי", "את", "לא", "תעשה", "ועשה", "ואידך", "סבר", "הקפת", "כל", "הראש", "שמה", "הקפה", "וכי", "אתא", "קרא", "למידחי", "לאו", "גרידא"]
def paragraph10 : List String := ["והאי", "תנא", "דמפיק", "לראשו", "ללאו", "גרידא", "דאתי", "עשה", "ודחי", "את", "לא", "תעשה", "ועשה", "מנלן", "נפקא", "ליה", "מזקנו"]
def paragraph11 : List String := ["דתניא", "זקנו", "מה", "ת\"ל", "לפי", "שנא'", "(ויקרא", "כא,", "ה)", "ופאת", "זקנם", "לא", "יגלחו", "יכול", "אף", "כהן", "מצורע", "כן", "ת\"ל", "זקנו"]
def paragraph12 : List String := ["ומאן", "דמפיק", "ליה", "לראשו", "לעשה", "ולא", "תעשה", "לילף", "מזקנו", "וליטעמיך", "דקיימא", "לן", "בעלמא"]
def context58ap3 : List String := ["אמר", "רבא", "דכ\"ע", "הקפת", "כל", "הראש", "לא", "שמה", "הקפה", "וכי", "אתא", "קרא", "כגון", "שהקיף", "ולבסוף", "גילח", "כיון", "דאילו", "גלחיה", "בחד", "זימנא", "לא", "מיחייב", "כי", "הקיף", "ולבסוף", "גילח", "נמי", "לא", "מיחייב"]
def context58ap4 : List String := ["ומי", "כתב", "קרא", "הכי", "והאמר", "ריש", "לקיש", "כל", "מקום", "שאתה", "מוצא", "עשה", "ול\"ת", "אם", "אתה", "יכול", "לקיים", "את", "שניהם", "מוטב", "ואם", "לאו", "יבוא", "עשה", "וידחה", "את", "ל\"ת"]
def context57bp8 : List String := ["לימא", "הקפת", "כל", "הראש", "תנאי", "היא", "דתנו", "רבנן", "(ויקרא", "יד,", "ט)", "ראשו", "מה", "תלמוד", "לומר", "לפי", "שנאמר", "לא", "תקיפו", "פאת", "ראשכם"]
def context58ap5 : List String := ["אלא", "דכ\"ע", "הקפת", "כל", "הראש", "שמה", "הקפה", "ומאן", "דמוקים", "לקרא", "למידחי", "ל\"ת", "ועשה", "לאו", "גרידא", "מנליה"]
def context58bp1 : List String := ["דלא", "אתי", "עשה", "ודחי", "את", "ל\"ת", "ועשה", "לילף", "מכהן", "דדחי"]
def context58bp2 : List String := ["אלא", "מכהן", "לא", "ילפינן", "מה", "לכהן", "שכן", "לאו", "שאינו", "שוה", "בכל", "נזיר", "מכהן", "נמי", "לא", "יליף", "שכן", "לאו", "שאינו", "שוה", "בכל"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph10 ++ paragraph11 ++ paragraph12

def needOverride (forbidden alternative : Bool) := forbidden && !alternative
def portableReason (special explicitSource : Bool) := !special && explicitSource

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context58ap3.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context58ap4.drop 4).take 3 = ["והאמר", "ריש", "לקיש"]) else
  false

theorem twoReadings (a : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (context57bp8.drop 17).take 4 = ["לא", "תקיפו", "פאת", "ראשכם"] ∧
     (context58ap5.drop 0).take 7 = ["אלא", "דכ\"ע", "הקפת", "כל", "הראש", "שמה", "הקפה"] ∧
     (words.drop 0).take 6 = ["יכול", "אף", "מצורע", "כן", "ת\"ל", "ראשו"] ∧
     (words.drop 30).take 4 = ["מאי", "לאו", "תנאי", "היא"]) ∧
    (needOverride true a = needOverride false a ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem beard (localRule : Bool) :
    ((words.drop 70).take 11 = ["דאתי", "עשה", "ודחי", "את", "לא", "תעשה", "ועשה", "מנלן", "נפקא", "ליה", "מזקנו"] ∧
     (words.drop 94).take 7 = ["יכול", "אף", "כהן", "מצורע", "כן", "ת\"ל", "זקנו"]) ∧
    (portableReason true localRule = false ∧ (portableReason false localRule = true ↔ localRule = true)) := by
  refine ⟨by decide, ?_⟩
  cases localRule <;> decide

theorem generalization (s : Bool) :
    ((context58bp1.drop 7).take 3 = ["לילף", "מכהן", "דדחי"] ∧
     (context58bp2.drop 6).take 5 = ["שכן", "לאו", "שאינו", "שוה", "בכל"] ∧
     (words.drop 105).take 5 = ["לעשה", "ולא", "תעשה", "לילף", "מזקנו"] ∧
     (words.drop 110).take 4 = ["וליטעמיך", "דקיימא", "לן", "בעלמא"]) ∧
    (portableReason s true ≠ true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SeparateSourcesForHeadAndBeard
