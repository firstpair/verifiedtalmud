import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 67a:4, 67a:6, 67a:10. Fix an otherwise included body of water. An exception does additional work only if the enclosure is recognized and the usual signs are missing. A reading excluding even enclosed pits from that permission loses this application. In the school of Rabbi Yishmael’s analysis follow Mattityah’s comparison. Model pits as contained and channels as uncontained. The two groups differ on the exceptional permission only where signs are absent. Rav Aḥa and Ravina are reported without individual assignment. Contrast the imagined exclusion of even marked fish in vessels with the reconstructed permission. On the marked subcase only vessel status separates the readings. -/
namespace Talmud.TheForceOfTheseYouMayEat
open Catalog

def paragraph4 : List String := ["אם", "כן", "תאכלו", "מאי", "אהני", "ליה"]
def paragraph6 : List String := ["אימא", "מאי", "ריבה", "בורות", "שיחין", "ומערות", "לאיסורא", "ומאי", "מיעט", "מיעט", "כלים", "א\"כ", "תאכלו", "מאי", "אהני", "ליה"]
def paragraph10 : List String := ["מאי", "טעמא", "דמאן", "דאמר", "אין", "לו", "מפורש", "דהאי", "הוא", "דקמוכח", "אהאיך", "דאי", "מהאיך", "הוה", "אמינא", "בכלים", "אע\"ג", "דאית", "ליה", "נמי", "לא", "תיכול"]
def context67ap5 : List String := ["דבי", "ר'", "ישמעאל", "תנא", "במים", "במים", "שתי", "פעמים", "אין", "זה", "כלל", "ופרט", "אלא", "ריבה", "ומיעט", "במים", "ריבה", "בימים", "ובנחלים", "מיעט", "במים", "חזר", "וריבה", "ריבה", "ומיעט", "וריבה", "ריבה", "הכל", "מאי", "רבי", "חריצין", "ונעיצין", "לאיסורא", "ומאי", "מיעט", "בורות", "שיחין", "ומערות", "להתירא"]
def context67ap7 : List String := ["ואיפוך", "אנא", "כדתני", "מתתיה", "דתני", "מתתיה", "בר", "יהודה", "מאי", "ראית", "לרבות", "בורות", "שיחין", "ומערות", "להתירא", "ולהוציא", "חריצין", "ונעיצין", "לאיסורא", "מרבה", "אני", "בורות", "שיחין", "ומערות", "שהן", "עצורים", "ככלים", "ומוציא", "אני", "חריצין", "ונעיצין", "שאין", "עצורין", "ככלים"]
def context67ap8 : List String := ["הי", "סתום", "והי", "מפורש", "פליגי", "בה", "רב", "אחא", "ורבינא", "חד", "אמר", "יש", "לו", "מפורש", "ואין", "לו", "סתום", "וחד", "אמר", "אין", "לו", "מפורש", "ויש", "לו", "סתום"]
def context67ap3 : List String := ["ואימא", "מה", "הפרט", "מפורש", "מים", "גדלין", "על", "גבי", "קרקע", "אף", "כל", "מים", "גדלין", "על", "גבי", "קרקע", "ומאי", "רבי", "אפי'", "בורות", "שיחין", "ומערות", "לאיסורא", "ומאי", "מיעט", "מיעט", "כלים"]
def context67ap9 : List String := ["מאי", "טעמא", "דמאן", "דאמר", "יש", "לו", "מפורש", "אמר", "לך", "מיניה", "הוא", "דקא", "משתרו", "כלים"]
def words : List String := paragraph4 ++ paragraph6 ++ paragraph10

def permitted (marks enclosed exceptionCase : Bool) := marks || (enclosed && exceptionCase)
def overread (vessels marks : Bool) := !vessels && marks

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((context67ap5.drop 2).take 1 = ["ישמעאל"]) else
  if p = «mattityah-b-yehuda» then decide ((context67ap7.drop 5).take 3 = ["מתתיה", "בר", "יהודה"]) else
  if p = «rav-aha» then decide ((context67ap8.drop 6).take 2 = ["רב", "אחא"]) else
  if p = «ravina-(i)» then decide ((context67ap8.drop 8).take 1 = ["ורבינא"]) else
  false

theorem workForWord (marks enclosed : Bool) :
    ((context67ap3.drop 18).take 5 = ["אפי'", "בורות", "שיחין", "ומערות", "לאיסורא"] ∧
     (words.drop 0).take 6 = ["אם", "כן", "תאכלו", "מאי", "אהני", "ליה"]) ∧
    ((permitted marks enclosed true ≠ permitted marks enclosed false ↔ marks = false ∧ enclosed = true)) := by
  refine ⟨by decide, ?_⟩
  cases marks <;> cases enclosed <;> decide

theorem enclosed (marks : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «mattityah-b-yehuda» = true ∧
     (words.drop 9).take 4 = ["בורות", "שיחין", "ומערות", "לאיסורא"] ∧
     (words.drop 17).take 5 = ["א\"כ", "תאכלו", "מאי", "אהני", "ליה"]) ∧
    (permitted marks true true ≠ permitted marks false true ↔ marks = false) := by
  refine ⟨by decide, ?_⟩
  cases marks <;> decide

theorem negativeClause (vessel : Bool) :
    (inPassage «rav-aha» = true ∧
     inPassage «ravina-(i)» = true ∧
     (context67ap9.drop 9).take 5 = ["מיניה", "הוא", "דקא", "משתרו", "כלים"] ∧
     (words.drop 26).take 3 = ["אין", "לו", "מפורש"] ∧
     (words.drop 37).take 7 = ["בכלים", "אע\"ג", "דאית", "ליה", "נמי", "לא", "תיכול"]) ∧
    (overread vessel true ≠ permitted true vessel true ↔ vessel = true) := by
  refine ⟨by decide, ?_⟩
  cases vessel <;> decide

end Talmud.TheForceOfTheseYouMayEat
