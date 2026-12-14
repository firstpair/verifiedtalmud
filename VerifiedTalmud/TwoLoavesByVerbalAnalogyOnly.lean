import VerifiedTalmud.Catalog
/-! 131a:4–5. Rabbi Ḥiyya bar Abba citing Rabbi Yoḥanan: Rabbi Eliezer did not say this for all mitzvot; for the two loaves he learned it only from a verbal analogy with the omer. The flags mark a preparation for a mitzva and a verse-based derivation for it. The first flag marks the omer, the second grain found already reaped. For the omer one reaps anyway; for the two loaves one who finds reaped grain does not reap, so the analogy must rest on free terms. -/
namespace Talmud.TwoLoavesByVerbalAnalogyOnly
open Catalog

def paragraph4 : List String := ["אמר", "ר'", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "לא", "לכל", "אמר", "ר'", "אליעזר", "מכשירי", "מצוה", "דוחין", "את", "השבת", "שהרי", "שתי", "הלחם", "חובת", "היום", "הן", "ולא", "למדן", "ר\"א", "אלא", "מגזירה", "שוה", "דתניא", "ר'", "אליעזר", "אומר", "מניין", "למכשירי", "שתי", "הלחם", "שדוחין", "את", "השבת", "נאמרה", "הבאה", "בעומר", "ונאמרה", "הבאה", "בשתי", "הלחם", "מה", "הבאה", "האמורה", "בעומר", "מכשירין", "דוחין", "את", "השבת", "אף", "הבאה", "האמורה", "בשתי", "הלחם", "מכשירין", "דוחין", "את", "השבת"]
def paragraph5 : List String := ["מופני", "דאי", "לא", "מופני", "איכא", "למיפרך", "מה", "לעומר", "שכן", "אם", "מצא", "קצור", "קוצר", "תאמר", "בשתי", "הלחם", "שאם", "מצא", "קצור", "אינו", "קוצר", "לאי", "אפנויי", "מופני", "מכדי", "כתיב", "(ויקרא", "כג,", "י)", "והבאתם", "את", "עומר", "ראשית", "קצירכם", "אל", "הכהן", "ביום", "הביאכם", "למה", "לי", "ש\"מ", "לאפנויי"]

def words : List String := paragraph4 ++ paragraph5
abbrev overrides (prepOfMitzvah analogy : Bool) := prepOfMitzvah && analogy
abbrev mustReap (omer foundReaped : Bool) := omer || !foundReaped

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 0).take 5 = ["אמר", "ר'", "חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 3 = ["א\"ר", "יוחנן", "לא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 7).take 5 = ["לא", "לכל", "אמר", "ר'", "אליעזר"]) else
  false

theorem textualCase (p a : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 12).take 5 = ["מכשירי", "מצוה", "דוחין", "את", "השבת"]) ∧
    (overrides p a = true ↔ p = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 80).take 5 = ["שאם", "מצא", "קצור", "אינו", "קוצר"]) ∧
    (mustReap true f = true ∧ mustReap false f = !f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TwoLoavesByVerbalAnalogyOnly
