import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 25a:11–12, 25a:13–14, 25a:24. Isolate the materiality and existing-duty conditions. Assume other prerequisites. A tangible object in a mitzva and a voluntary intangible act witness the two opposite differences. Model the specific example of obligatory charity and assume the contrasting gift is wholly voluntary. Only the latter supplies an unconstrained pair of alternatives. Distinguish reversal of polarity from availability of a future version in Rav and Shmuel’s readings of Rabbi Akiva. The proposed parallel can fail when one condition holds alone. -/
namespace Talmud.InvertingAnOathAndChangingItsTime
open Catalog

def paragraph11 : List String := ["גמ׳", "ת\"ר", "חומר", "בנדרים", "מבשבועות", "חומר", "בשבועות", "מבנדרים", "חומר", "בנדרים", "שהנדרים", "חלים", "על", "דבר", "מצוה", "כדבר", "הרשות", "מה", "שאין", "כן", "בשבועות"]
def paragraph12 : List String := ["חומר", "בשבועות", "שהשבועות", "חלות", "על", "דבר", "שאין", "בו", "ממש", "כדבר", "שיש", "בו", "ממש", "מה", "שאין", "כן", "בנדרים:"]
def paragraph13 : List String := ["כיצד", "אמר", "שבועה", "שאתן", "לפלוני", "ושלא", "אתן:", "מאי", "אתן", "אילימא", "צדקה", "לעני", "מושבע", "ועומד", "מהר", "סיני", "הוא", "שנאמר", "(דברים", "טו,", "י)", "נתון", "תתן", "לו"]
def paragraph14 : List String := ["אלא", "מתנה", "לעשיר:"]
def paragraph24 : List String := ["לימא", "בפלוגתא"]
def context25ap18 : List String := ["רב", "אמר", "חייב", "איתיה", "בלאו", "והן", "ושמואל", "אמר", "פטור", "ליתיה", "בלהבא"]
def context25ap23 : List String := ["כי", "פליגי", "אליבא", "דר\"ע", "רב", "כר\"ע", "ושמואל", "אמר", "עד", "כאן", "לא", "מחייב", "ר\"ע", "התם", "לשעבר", "אלא", "מלתא", "דאיתא", "בלהבא", "מחייב", "ר\"ע", "לשעבר", "אבל", "מידי", "דליתיה", "בלהבא", "לא"]
def context25bp1 : List String := ["דרבי", "יהודה", "בן", "בתירא", "ורבנן", "קמיפלגי", "דתנן", "נשבע", "לבטל", "את", "המצוה", "ולא", "ביטל", "פטור", "לקיים", "את", "המצוה", "ולא", "קיים", "פטור", "שהיה", "בדין", "שיהא", "חייב", "כדברי", "ר'", "יהודה", "בן", "בתירא", "דאמר", "רבי", "יהודה", "בן", "בתירא", "ומה", "אם", "הרשות", "שאינו", "מושבע", "עליה", "מהר", "סיני", "הרי", "הוא", "חייב", "עליה", "מצוה", "שמושבע", "עליה", "מהר", "סיני", "אינו", "דין", "שיהא", "חייב", "עליה"]
def context25bp2 : List String := ["אמרו", "לו", "לא", "אם", "אמרת", "בשבועת", "הרשות", "שכן", "עשה", "בה", "לאו", "כהן", "תאמר", "בשבועת", "מצוה", "שכן", "לא", "עשה", "בה", "לאו", "כהן"]
def context25bp5 : List String := ["כי", "פליגי", "אליבא", "דרבנן", "שמואל", "כרבנן", "ורב", "כי", "לא", "מחייבי", "רבנן", "בלאו", "והן", "דכתיב", "(ויקרא", "ה,", "ד)", "להרע", "או", "להיטיב", "בהדיא", "אבל", "להבא", "ולשעבר", "דמריבויא", "דקראי", "אתו", "מחייבי"]
def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph24

def vow (tangible : Bool) := tangible
def oath (free : Bool) := free
def qualifies (bothPolarities future required : Bool) :=
  bothPolarities && (!required || future)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context25ap18.drop 0).take 3 = ["רב", "אמר", "חייב"]) else
  if p = «shmuel-(amora)» then decide ((context25ap18.drop 6).take 3 = ["ושמואל", "אמר", "פטור"]) else
  if p = «rabbi-akiva» then decide ((context25ap23.drop 2).take 2 = ["אליבא", "דר\"ע"]) else
  if p = «yehuda-ben-beteira-unspecified» then decide ((context25bp1.drop 0).take 4 = ["דרבי", "יהודה", "בן", "בתירא"]) else
  false

theorem oppositeStrengths (t f : Bool) :
    ((words.drop 10).take 7 = ["שהנדרים", "חלים", "על", "דבר", "מצוה", "כדבר", "הרשות"] ∧
     (words.drop 23).take 7 = ["שהשבועות", "חלות", "על", "דבר", "שאין", "בו", "ממש"]) ∧
    (((vow t && !oath f) = true ↔ t = true ∧ f = false) ∧ ((!vow t && oath f) = true ↔ t = false ∧ f = true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases f <;> decide

theorem whichGift (alreadyDue : Bool) :
    ((words.drop 47).take 8 = ["אילימא", "צדקה", "לעני", "מושבע", "ועומד", "מהר", "סיני", "הוא"] ∧
     (words.drop 62).take 3 = ["אלא", "מתנה", "לעשיר:"]) ∧
    (oath (!alreadyDue) ≠ oath true ↔ alreadyDue = true) := by
  refine ⟨by decide, ?_⟩
  cases alreadyDue <;> decide

theorem twoDimensions (p f : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «yehuda-ben-beteira-unspecified» = true ∧
     (context25bp2.drop 7).take 5 = ["שכן", "עשה", "בה", "לאו", "כהן"] ∧
     (context25bp5.drop 21).take 7 = ["אבל", "להבא", "ולשעבר", "דמריבויא", "דקראי", "אתו", "מחייבי"] ∧
     (words.drop 65).take 2 = ["לימא", "בפלוגתא"]) ∧
    (qualifies p f false ≠ qualifies p f true ↔ p = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases f <;> decide

end Talmud.InvertingAnOathAndChangingItsTime
