import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 100b:9, 100b:10. Rav Ashi cites Rabbi Yehuda to Rav Aḥa. In the discussion of Rav Avya and Rami bar Pappa’s sister, retain Rav Yosef’s time, Abaye’s place and Rava’s custom requirements. A nearby burial just before sunset supplies the example where the custom exists. In the four-by-six chamber, fix the two rear niches and a symmetric layout. Read the width of six handbreadths across the page break and take six handbreadths per cubit. Compute total opening width without assuming any spacing. -/
namespace Talmud.StandingAtTwilightAndBurialNiches
open Catalog

def paragraph9 : List String := ["מיתיבי", "אמרו", "לו", "אם", "כן", "אף", "בשבת", "מותר", "לעשות", "כן", "ואי", "אמרת", "בבית", "הקברות", "וביום", "א'", "בית", "הקברות", "בשבת", "מאי", "בעי", "בעיר", "הסמוכה", "לבית", "הקברות", "דאמטיוהו", "בין", "השמשות:"]
def paragraph10 : List String := ["מתני׳", "המוכר", "מקום", "לחברו", "לעשות", "לו", "קבר", "וכן", "המקבל", "מחברו", "לעשות", "לו", "קבר", "עושה", "תוכה", "של", "מערה", "ד'", "אמות", "על", "שש", "ופותח", "לתוכה", "שמונה", "כוכין", "שלש", "מכאן", "ושלש", "מכאן", "ושנים", "מכנגדן", "וכוכין", "ארכן", "ארבע", "אמות", "ורומן", "שבע"]
def context100bp7 : List String := ["אחתיה", "דרמי", "בר", "פפא", "הוה", "נסיבא", "ליה", "לרב", "אויא", "שכיבא", "עבד", "לה", "מעמד", "ומושב", "א\"ר", "יוסף", "טעה", "בתרתי", "טעה", "שאין", "עושין", "אלא", "בקרובים", "והוא", "עבד", "אפילו", "ברחוקים", "וטעה", "שאין", "עושין", "אלא", "ביום", "ראשון", "והוא", "עבד", "ביום", "שני"]
def context100bp8 : List String := ["אביי", "אמר", "בהא", "נמי", "טעה", "שאין", "עושין", "אלא", "בבית", "הקברות", "והוא", "עשה", "בעיר", "רבא", "אמר", "בהא", "נמי", "טעה", "שאין", "עושין", "אלא", "במקום", "שנהגו", "והתם", "לא", "נהוג"]
def context100bp6 : List String := ["א\"ל", "רב", "אחא", "בריה", "דרבא", "לרב", "אשי", "היכי", "עבדי", "א\"ל", "כדתניא", "אמר", "רבי", "יהודה", "ביהודה", "בראשונה", "לא", "היו", "פוחתין", "משבעה", "מעמדות", "ומושבות", "למת", "כגון", "עמדו", "יקרים", "עמודו", "שבו", "יקרים", "שבו", "אמרו", "לו", "א\"כ", "אף", "בשבת", "מותר", "לעשות", "כן"]
def context101ap1 : List String := ["ורחבן", "ששה"]
def words : List String := paragraph9 ++ paragraph10

def possibleReturn (near twilight localPractice : Bool) := near && twilight && localPractice
def niches (side rear : Nat) := 2*side + rear

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((context100bp7.drop 14).take 2 = ["א\"ר", "יוסף"]) else
  if p = «rami-b-pappa» then decide ((context100bp7.drop 0).take 4 = ["אחתיה", "דרמי", "בר", "פפא"]) else
  if p = «rav-avya» then decide ((context100bp7.drop 7).take 2 = ["לרב", "אויא"]) else
  if p = «abaye» then decide ((context100bp8.drop 0).take 2 = ["אביי", "אמר"]) else
  if p = «rava» then decide ((context100bp8.drop 13).take 2 = ["רבא", "אמר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context100bp6.drop 11).take 3 = ["אמר", "רבי", "יהודה"]) else
  if p = «rav-ashi» then decide ((context100bp6.drop 5).take 2 = ["לרב", "אשי"]) else
  if p = «rav-aha-b-rava» then decide ((context100bp6.drop 1).take 4 = ["רב", "אחא", "בריה", "דרבא"]) else
  false

theorem nearby (custom : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rami-b-pappa» = true ∧
     inPassage «rav-avya» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-aha-b-rava» = true ∧
     (words.drop 5).take 5 = ["אף", "בשבת", "מותר", "לעשות", "כן"] ∧
     (words.drop 21).take 7 = ["בעיר", "הסמוכה", "לבית", "הקברות", "דאמטיוהו", "בין", "השמשות:"]) ∧
    (possibleReturn true true custom = custom ∧ possibleReturn true false custom = false) := by
  refine ⟨by decide, ?_⟩
  cases custom <;> decide

theorem arrangement (side : Nat) :
    ((context101ap1.drop 0).take 2 = ["ורחבן", "ששה"] ∧
     (words.drop 51).take 8 = ["שמונה", "כוכין", "שלש", "מכאן", "ושלש", "מכאן", "ושנים", "מכנגדן"] ∧
     (words.drop 59).take 6 = ["וכוכין", "ארכן", "ארבע", "אמות", "ורומן", "שבע"]) ∧
    (niches side 2 = 8 → side = 3 ∧ 6*side = 18 ∧ 6*side < 6*6) := by
  refine ⟨by decide, ?_⟩
  unfold niches
  omega

end Talmud.StandingAtTwilightAndBurialNiches
