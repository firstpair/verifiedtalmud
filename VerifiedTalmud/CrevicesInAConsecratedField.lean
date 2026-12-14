import VerifiedTalmud.Catalog
/-! 61a:4–7. The flags mark a sale, a crevice ten handbreadths deep, and a crevice full of water. Mar Ukva bar Ḥama limits the exclusion for consecration to crevices full of water. Rav Pappa explains that a buyer does not want his field to look like two or three separate plots, so in a sale depth alone excludes the crevice. -/
namespace Talmud.CrevicesInAConsecratedField
open Catalog

def paragraph4 : List String := ["אמר", "מר", "עוקבא", "בר", "חמא", "הכא", "בנקעים", "מלאים", "מים", "עסקינן", "משום", "דלאו", "בני", "זריעה", "נינהו", "דיקא", "נמי", "דקתני", "דומיא", "דסלעים", "גבוהים", "ש\"מ"]
def paragraph5 : List String := ["אי", "הכי", "אפילו", "פחות", "מיכן", "נמי", "הנהו", "נאגני", "דארעא", "מיקרו", "שדרא", "דארעא", "מקרו"]
def paragraph6 : List String := ["גבי", "מכר", "תנן", "האומר", "לחבירו", "בית", "כור", "עפר", "אני", "מוכר", "לך", "והיו", "שם", "נקעים", "עמוקים", "עשרה", "טפחים", "או", "סלעים", "גבוהים", "עשרה", "טפחים", "אין", "נמדדים", "עמה", "פחות", "מכאן", "נמדדים", "עמה", "ואמר", "מר", "עוקבא", "בר", "חמא", "אע\"פ", "שאין", "מלאים", "מים"]
def paragraph7 : List String := ["מ\"ט", "אמר", "רב", "פפא", "לפי", "שאין", "אדם", "רוצה", "שיתן", "את", "מעותיו", "בשדה", "אחת", "ויראה", "לו", "כשנים", "וכשלשה", "מקומות"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev excluded (sale deep filled : Bool) := deep && (sale || filled)

def inPassage (p : Person) : Bool :=
  if p = «mar-ukva-b-chama» then decide ((words.drop 1).take 4 = ["מר", "עוקבא", "בר", "חמא"]) else
  if p = «rav-pappa» then decide ((words.drop 75).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (d f : Bool) :
    (inPassage «mar-ukva-b-chama» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 5).take 5 = ["הכא", "בנקעים", "מלאים", "מים", "עסקינן"]) ∧
    (excluded false d f = true ↔ d = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases f <;> decide

theorem consequence (d f : Bool) :
    (inPassage «mar-ukva-b-chama» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 77).take 9 = ["לפי", "שאין", "אדם", "רוצה", "שיתן", "את", "מעותיו", "בשדה", "אחת"]) ∧
    (excluded true d f = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases f <;> decide

end Talmud.CrevicesInAConsecratedField
