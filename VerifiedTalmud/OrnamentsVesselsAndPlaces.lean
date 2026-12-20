import VerifiedTalmud.Catalog
/-! 51b:12, 51b:21, 51b:24. Ḥiyya bar Yosef reports Rabbi Oshaya’s comparison. The proposed reverse would include everything and leave the extra expression redundant. It changes the result only for nonornamental objects in this comparison. On idols Rabbi Akiva and Rabbi Yishmael reverse the two ownership cases. They disagree before worship, while use suffices on both accounts. Keep implements separate. The derivation continued on 52a transfers the reference to implements. Natural mountains are excluded from this application. -/
namespace Talmud.OrnamentsVesselsAndPlaces
open Catalog

def paragraph12 : List String := ["ואימא", "עליהם", "דומיא", "דעמהם", "מה", "עמהם", "כל", "מה", "שעמהם", "אף", "עליהם", "כל", "שעליהם", "א\"כ", "לא", "יאמר", "עליהם"]
def paragraph21 : List String := ["עבודת", "כוכבים", "של", "עובד", "כוכבים", "אסורה", "מיד:", "מתני'", "מני", "ר\"ע", "היא", "דתניא", "(דברים", "יב,", "ב)", "אבד", "תאבדון", "את", "כל", "המקומות", "אשר", "עבדו", "שם", "הגוים", "בכלים", "שנשתמשו", "בהן", "לעבודת", "כוכבים", "הכתוב", "מדבר"]
def paragraph24 : List String := ["אמר", "מר", "בכלים", "שנשתמשו", "בהן", "לעבודת", "כוכבים", "הכתוב", "מדבר", "הא", "מקומות", "כתיב", "אם", "אינו", "ענין", "למקומות", "דלא", "מיתסרי", "דכתיב", "(דברים", "יב,", "ב)", "אלהיהם", "על", "ההרים", "ולא", "ההרים", "אלהיהם"]
def context51bp10 : List String := ["גמ׳", "מנהני", "מילי", "א\"ר", "חייא", "בר", "יוסף", "א\"ר", "אושעיא", "כתוב", "אחד", "אומר", "(דברים", "כט,", "טז)", "ותראו", "את", "שקוציהם", "ואת", "גלוליהם", "עץ", "ואבן", "כסף", "וזהב", "אשר", "עמהם", "וכתוב", "אחד", "אומר", "(דברים", "ז,", "כה)", "לא", "תחמוד", "כסף", "וזהב", "עליהם", "הא", "כיצד"]
def context51bp21 : List String := ["עבודת", "כוכבים", "של", "עובד", "כוכבים", "אסורה", "מיד:", "מתני'", "מני", "ר\"ע", "היא", "דתניא", "(דברים", "יב,", "ב)", "אבד", "תאבדון", "את", "כל", "המקומות", "אשר", "עבדו", "שם", "הגוים", "בכלים", "שנשתמשו", "בהן", "לעבודת", "כוכבים", "הכתוב", "מדבר"]
def context51bp22 : List String := ["יכול", "עשאום", "ולא", "גמרום", "גמרום", "ולא", "הביאום", "הביאום", "ולא", "נשתמשו", "בהן", "יכול", "יהו", "אסורים", "ת\"ל", "אשר", "עבדו", "שם", "הגוים", "שאין", "אסורין", "עד", "שיעבדו", "מכאן", "אמרו", "עבודת", "כוכבים", "של", "עובד", "כוכבים", "אינה", "אסורה", "עד", "שתיעבד", "ושל", "ישראל", "אסורה", "מיד", "דברי", "ר'", "ישמעאל"]
def context51bp11 : List String := ["עמהם", "דומיא", "דעליהם", "מה", "עליהם", "דבר", "של", "נוי", "אסור", "שאינו", "של", "נוי", "מותר", "אף", "עמהם", "דבר", "של", "נוי", "אסור", "ושאינו", "של", "נוי", "מותר"]
def context51bp23 : List String := ["ר\"ע", "אומר", "חילוף", "הדברים", "עבודת", "כוכבים", "של", "עובד", "כוכבים", "אסורה", "מיד", "ושל", "ישראל", "עד", "שתיעבד"]
def context52ap1 : List String := ["תנהו", "ענין", "לכלים", "מכאן", "אמרו", "עבודת", "כוכבים", "של", "עובד", "כוכבים", "אינה", "אסורה", "אלא", "עד", "שתעבד", "ושל", "ישראל", "מיד"]
def words : List String := paragraph12 ++ paragraph21 ++ paragraph24

def restricted (ornament broad : Bool) := broad || ornament
def immediate (akiva gentile used : Bool) := used || (akiva == gentile)
def applies (vessel used : Bool) := vessel && used

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-yosef» then decide ((context51bp10.drop 4).take 3 = ["חייא", "בר", "יוסף"]) else
  if p = «rabbi-oshaya» then decide ((context51bp10.drop 8).take 1 = ["אושעיא"]) else
  if p = «rabbi-akiva» then decide ((context51bp21.drop 9).take 1 = ["ר\"ע"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((context51bp22.drop 40).take 1 = ["ישמעאל"]) else
  false

theorem direction (decor : Bool) :
    (inPassage «rav-hiyya-b-yosef» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (context51bp11.drop 13).take 6 = ["אף", "עמהם", "דבר", "של", "נוי", "אסור"] ∧
     (words.drop 0).take 4 = ["ואימא", "עליהם", "דומיא", "דעמהם"] ∧
     (words.drop 13).take 4 = ["א\"כ", "לא", "יאמר", "עליהם"]) ∧
    (restricted decor true ≠ restricted decor false ↔ decor = false) := by
  refine ⟨by decide, ?_⟩
  cases decor <;> decide

theorem when (gent used : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (context51bp23.drop 11).take 4 = ["ושל", "ישראל", "עד", "שתיעבד"] ∧
     (words.drop 17).take 7 = ["עבודת", "כוכבים", "של", "עובד", "כוכבים", "אסורה", "מיד:"] ∧
     (words.drop 41).take 5 = ["בכלים", "שנשתמשו", "בהן", "לעבודת", "כוכבים"]) ∧
    (immediate true gent used ≠ immediate false gent used ↔ used = false) := by
  refine ⟨by decide, ?_⟩
  cases gent <;> cases used <;> decide

theorem places (used : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (context52ap1.drop 0).take 3 = ["תנהו", "ענין", "לכלים"] ∧
     (words.drop 57).take 3 = ["הא", "מקומות", "כתיב"] ∧
     (words.drop 70).take 6 = ["אלהיהם", "על", "ההרים", "ולא", "ההרים", "אלהיהם"]) ∧
    (applies false used = false ∧ applies true used = used) := by
  refine ⟨by decide, ?_⟩
  cases used <;> decide

end Talmud.OrnamentsVesselsAndPlaces
