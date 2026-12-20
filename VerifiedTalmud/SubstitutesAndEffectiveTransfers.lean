import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 47b:1, 47b:4, 47b:5. Rami bar Ḥama contrasts a person binding himself with the theory that replacements count as growth. The attempted proof by Rav Aḥa bar Minyumi tests the extension to another person. Apply Rava’s distinction to the second proposed proof. Encode a stricter test requiring permission as well as subsequent validity. The sale case separates the tests without granting initial permission. Track the restriction in one direction, imposed either directly or by including both directions. Contrast the pilgrims’ common property with property belonging to members of the city. -/
namespace Talmud.SubstitutesAndEffectiveTransfers
open Catalog

def paragraph1 : List String := ["או", "דילמא", "משום", "דחילופין", "כגידולין", "דמי", "לא", "שנא", "הוא", "ולא", "שנא", "חברו"]
def paragraph4 : List String := ["אלא", "ת\"ש", "המקדש", "בערלה", "אינה", "מקודשת", "מכרן", "וקידש", "בדמיהן", "הרי", "זו", "מקודשת", "הכא", "נמי", "לכתחילה", "הוא", "דלא", "ואי", "עבד", "עבד:"]
def paragraph5 : List String := ["מתני׳", "הריני", "עליך", "חרם", "המודר", "אסור", "הרי", "את", "עלי", "חרם", "הנודר", "אסור", "הריני", "עליך", "ואת", "עלי", "שניהם", "אסורין", "ושניהם", "מותרין", "בדבר", "של", "עולי", "בבל"]
def context47ap4 : List String := ["בעי", "רמי", "בר", "חמא", "אמר", "קונם", "פירות", "האלו", "על", "פלוני", "מהו", "בחילופיהן", "מי", "אמרינן", "גבי", "דיליה", "הואיל", "ואדם", "אוסר", "פירות", "חבירו", "על", "עצמו", "אדם", "אוסר", "דבר", "שלא", "בא", "לעולם", "על", "עצמו", "גבי", "חבירו", "הואיל", "ואין", "אדם", "אוסר", "פירות", "חבירו", "על", "חבירו", "אין", "אדם", "אוסר", "דבר", "שלא", "בא", "לעולם", "על", "חבירו"]
def context47bp2 : List String := ["אמר", "רב", "אחא", "בר", "מניומי", "ת\"ש", "האומר", "לאשתו", "קונם", "שאני", "נהנה", "ליך", "לווה", "ובעלי", "חובין", "באין", "ונפרעין", "מ\"ט", "בעלי", "חובין", "נפרעין", "לאו", "משום", "דחילופין", "לאו", "כגידולין", "דמי"]
def context47bp3 : List String := ["אמר", "רבא", "דילמא", "לכתחילה", "הוא", "דלא", "ואי", "עבד", "עבד"]
def context48ap1 : List String := ["ואסורים", "בדבר", "של", "אותה", "העיר", "ואיזהו", "דבר", "של", "עולי", "בבל", "כגון", "הר", "הבית", "והעזרות", "והבור", "שבאמצע", "הדרך", "ואיזהו", "דבר", "של", "אותה", "העיר", "כגון", "הרחבה", "והמרחץ", "ובית", "הכנסת", "והתיבה", "והספרים", "והכותב", "חלקו", "לנשיא"]
def words : List String := paragraph1 ++ paragraph4 ++ paragraph5

def extendsTo (self likeGrowth : Bool) := self || likeGrowth
def barred (direct reciprocal commonProperty : Bool) := (direct || reciprocal) && !commonProperty

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((context47ap4.drop 1).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rav-aha-b-rav-minyomi» then decide ((context47bp2.drop 1).take 4 = ["רב", "אחא", "בר", "מניומי"]) else
  if p = «rava» then decide ((context47bp3.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem substitution (s : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-aha-b-rav-minyomi» = true ∧
     (words.drop 2).take 10 = ["משום", "דחילופין", "כגידולין", "דמי", "לא", "שנא", "הוא", "ולא", "שנא", "חברו"]) ∧
    (extendsTo s true ≠ extendsTo s false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem sale (v p : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 18).take 6 = ["מכרן", "וקידש", "בדמיהן", "הרי", "זו", "מקודשת"] ∧
     (words.drop 26).take 6 = ["לכתחילה", "הוא", "דלא", "ואי", "עבד", "עבד:"]) ∧
    ((v && p) ≠ v ↔ v = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases p <;> decide

theorem collective (d r : Bool) :
    ((context48ap1.drop 0).take 5 = ["ואסורים", "בדבר", "של", "אותה", "העיר"] ∧
     (words.drop 44).take 12 = ["הריני", "עליך", "ואת", "עלי", "שניהם", "אסורין", "ושניהם", "מותרין", "בדבר", "של", "עולי", "בבל"]) ∧
    (barred d r false ≠ barred d r true ↔ d = true ∨ r = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases r <;> decide

end Talmud.SubstitutesAndEffectiveTransfers
