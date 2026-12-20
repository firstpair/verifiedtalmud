import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 66a:11, 66a:17–19, 66a:20–21, 66a:22–23, 66a:27. Represent the shared expression as settling the sanction alone. Compare a complete pair of sources with the sanction alone, in view of the next question about the distinct warning. The first case involves vulnerability, the leader and judge elevated status. With either feature present alone one of the proposed exceptions always misses that example. A rule for anyone singled out in either direction fits both examples without covering an ordinary parent. This is a countermodel to that inference alone. For this proposal transfer a redundant human office case. Rabbi Yishmael reads the word of judges and Rabbi Akiva of the divine. Test when that change itself blocks the proposed reassignment. Compare an exclusive primary meaning with the dual reading inferred on the next side. The extra wording supplies the complementary sense even on the sacred reading cited by Rabbi Akiva and in Rabbi Eliezer ben Yaakov’s warning. -/
namespace Talmud.AWarningFromThreeCases
open Catalog

def paragraph11 : List String := ["מות", "יומת", "בסקילה", "אתה", "אומר", "בסקילה", "או", "אינו", "אלא", "באחת", "מכל", "מיתות", "האמורות", "בתורה", "נאמר", "כאן", "דמיו", "בו", "ונאמר", "להלן", "(ויקרא", "כ,", "יא)", "דמיהם", "בם", "מה", "להלן", "בסקילה", "אף", "כאן", "בסקילה"]
def paragraph17 : List String := ["ת\"ל", "(ויקרא", "יט,", "יד)", "לא", "תקלל", "חרש", "באומללים", "שבעמך", "הכתוב", "מדבר"]
def paragraph18 : List String := ["מה", "לחרש", "שכן", "חרישתו", "גרמה", "לו"]
def paragraph19 : List String := ["נשיא", "ודיין", "יוכיחו", "מה", "לנשיא", "ודיין", "שכן", "גדולתן", "גרמה", "להן", "חרש", "יוכיח"]
def paragraph20 : List String := ["וחזר", "הדין", "לא", "ראי", "זה", "כראי", "זה", "ולא", "ראי", "זה", "כראי", "זה", "הצד", "השוה", "שבהן", "שהן", "בעמך", "ואתה", "מוזהר", "על", "קללתן", "אף", "אני", "אביא", "אביך", "שבעמך", "ואתה", "מוזהר", "על", "קללתו"]
def paragraph21 : List String := ["מה", "לצד", "השוה", "שבהן", "שכן", "משונין"]
def paragraph22 : List String := ["אלא", "א\"כ", "נכתוב", "קרא", "או", "אלהים", "וחרש", "או", "נשיא", "וחרש", "אלהים", "למה", "לי", "אם", "אינו", "ענין", "לגופו", "תנהו", "ענין", "לאביו"]
def paragraph23 : List String := ["הניחא", "למאן", "דאמר", "אלהים", "חול", "אלא", "למאן", "דאמר", "קודש", "מאי", "איכא", "למימר"]
def paragraph27 : List String := ["א\"כ", "לכתוב", "קרא", "לא", "תקל"]
def context66ap24 : List String := ["דתניא", "אלהים", "חול", "דברי", "רבי", "ישמעאל", "רבי", "עקיבא", "אומר", "אלהים", "קודש", "ותניא", "רבי", "אליעזר", "בן", "יעקב", "אומר", "אזהרה", "למברך", "את", "השם", "מניין", "תלמוד", "לומר", "אלהים", "לא", "תקלל"]
def context66ap12 : List String := ["עונש", "שמענו", "אזהרה", "מניין", "ת\"ל", "(שמות", "כב,", "כז)", "אלהים", "לא", "תקלל", "וגו'", "אם", "היה", "אביו", "דיין", "הרי", "הוא", "בכלל", "אלהים", "לא", "תקלל", "ואם", "היה", "אביו", "נשיא", "הרי", "הוא", "בכלל", "(שמות", "כב,", "כז)", "ונשיא", "בעמך", "לא", "תאור"]
def context66bp1 : List String := ["מאי", "לא", "תקלל", "ש\"מ", "תרתי:"]
def words : List String := paragraph11 ++ paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21 ++ paragraph22 ++ paragraph23 ++ paragraph27

def singled (vulnerable senior : Bool) := vulnerable || senior
def reassigned (ordinary redundant : Bool) := ordinary && redundant
def bothReadings (judge explicitExtra : Bool) := (judge || explicitExtra, !judge || explicitExtra)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((context66ap24.drop 4).take 2 = ["רבי", "ישמעאל"]) else
  if p = «rabbi-akiva» then decide ((context66ap24.drop 6).take 2 = ["רבי", "עקיבא"]) else
  if p = «eliezer-ben-yaakov-sanhedrin-66a» then decide ((context66ap24.drop 12).take 4 = ["רבי", "אליעזר", "בן", "יעקב"]) else
  false

theorem independentQuestions (s w : Bool) :
    ((context66ap12.drop 12).take 4 = ["אם", "היה", "אביו", "דיין"] ∧
     (words.drop 14).take 4 = ["נאמר", "כאן", "דמיו", "בו"] ∧
     (words.drop 23).take 8 = ["דמיהם", "בם", "מה", "להלן", "בסקילה", "אף", "כאן", "בסקילה"]) ∧
    ((s && w) ≠ s ↔ s = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases w <;> decide

theorem twoExceptions (v s : Bool) :
    ((words.drop 35).take 3 = ["לא", "תקלל", "חרש"] ∧
     (words.drop 42).take 6 = ["מה", "לחרש", "שכן", "חרישתו", "גרמה", "לו"] ∧
     (words.drop 51).take 7 = ["מה", "לנשיא", "ודיין", "שכן", "גדולתן", "גרמה", "להן"]) ∧
    (singled v s = true → ((v && s) = false ↔ v ≠ s)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases s <;> decide

theorem commonObjection :
    ((words.drop 72).take 5 = ["הצד", "השוה", "שבהן", "שהן", "בעמך"] ∧
     (words.drop 90).take 6 = ["מה", "לצד", "השוה", "שבהן", "שכן", "משונין"]) ∧
    (singled true false = true ∧ singled false true = true ∧ singled false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem spareClause (r : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 109).take 7 = ["אם", "אינו", "ענין", "לגופו", "תנהו", "ענין", "לאביו"] ∧
     (words.drop 121).take 7 = ["אלא", "למאן", "דאמר", "קודש", "מאי", "איכא", "למימר"]) ∧
    (reassigned true r ≠ reassigned false r ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem extraLetter (j e : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «eliezer-ben-yaakov-sanhedrin-66a» = true ∧
     (context66bp1.drop 0).take 5 = ["מאי", "לא", "תקלל", "ש\"מ", "תרתי:"] ∧
     (words.drop 128).take 5 = ["א\"כ", "לכתוב", "קרא", "לא", "תקל"]) ∧
    (bothReadings j e = (true,true) ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases e <;> decide

end Talmud.AWarningFromThreeCases
