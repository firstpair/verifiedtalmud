import VerifiedTalmud.Catalog
/-! 42a:3–4. A false argument means no meal was fixed on it. Rabbi Muna and Rav Yehuda bar Ḥaviva have no catalog entries and are not linked. The flag records fixing a meal on it, the distinction Rav Yehuda draws for the ruling he reported in Shmuel’s name. -/
namespace Talmud.PatKisninBlessing
open Catalog

def paragraph3 : List String := ["רב", "יהודה", "הוה", "עסיק", "ליה", "לבריה", "בי", "רב", "יהודה", "בר", "חביבא", "אייתו", "לקמייהו", "פת", "הבאה", "בכסנין", "כי", "אתא", "שמעינהו", "דקא", "מברכי", "המוציא", "אמר", "להו", "מאי", "ציצי", "דקא", "שמענא", "דילמא", "המוציא", "לחם", "מן", "הארץ", "קא", "מברכיתו", "אמרי", "ליה", "אין", "דתניא", "רבי", "מונא", "אמר", "משום", "רבי", "יהודה", "פת", "הבאה", "בכסנין", "מברכין", "עליה", "המוציא", "ואמר", "שמואל", "הלכה", "כרבי", "מונא"]
def paragraph4 : List String := ["אמר", "להו", "אין", "הלכה", "כרבי", "מונא", "אתמר", "אמרי", "ליה", "והא", "מר", "הוא", "דאמר", "משמיה", "דשמואל", "לחמניות", "מערבין", "בהן", "ומברכין", "עליהן", "המוציא", "שאני", "התם", "דקבע", "סעודתיה", "עלייהו", "אבל", "היכא", "דלא", "קבע", "סעודתיה", "עלייהו", "לא"]

def words : List String := paragraph3 ++ paragraph4
abbrev hamotzi (fixedMeal : Bool) := fixedMeal

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 3 = ["רב", "יהודה", "הוה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 52).take 1 = ["שמואל"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 58).take 5 = ["אין", "הלכה", "כרבי", "מונא", "אתמר"]) ∧
    (hamotzi false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 77).take 5 = ["שאני", "התם", "דקבע", "סעודתיה", "עלייהו"] ∧
     (words.drop 82).take 7 = ["אבל", "היכא", "דלא", "קבע", "סעודתיה", "עלייהו", "לא"]) ∧
    (hamotzi f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.PatKisninBlessing
