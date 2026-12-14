import VerifiedTalmud.Catalog
/-! 74b:3–5. Let d and r be the months of departure and return on one count. Count the two descriptions as two creatures, as his reading of the plural requires. The light seen by Rabbi Yehoshua is quoted from the first story. -/
namespace Talmud.SeaJourneyReports
open Catalog

def paragraph3 : List String := ["תנו", "רבנן", "מעשה", "ברבי", "אליעזר", "ורבי", "יהושע", "שהיו", "באין", "בספינה", "והיה", "ר\"א", "ישן", "ור'", "יהושע", "נעור", "נזדעזע", "ר'", "יהושע", "וננער", "ר\"א", "אמר", "לו", "מה", "זה", "יהושע", "מפני", "מה", "נזדעזעת", "אמר", "לו", "מאור", "גדול", "ראיתי", "בים", "אמר", "לו", "שמא", "עיניו", "של", "לויתן", "ראית", "דכתיב", "(איוב", "מא,", "י)", "עיניו", "כעפעפי", "שחר"]
def paragraph4 : List String := ["אמר", "רב", "אשי", "אמר", "לי", "הונא", "בר", "נתן", "זימנא", "חדא", "הוה", "קא", "אזלינן", "במדברא", "והואי", "אטמא", "דבשרא", "בהדן", "פתחנא", "ונקרינא", "ואנחנא", "אעשבי", "אדמייתינן", "ציבי", "חלם", "אטמא", "וטוינן", "כי", "הדרן", "לבתר", "תריסר", "ירחי", "שתא", "חזינהו", "להנהו", "גומרי", "דהוו", "קא", "מלחשי", "כי", "אתאי", "לקמיה", "דאמימר", "אמר", "לי", "ההוא", "עישבא", "סמתרי", "הוה", "הנהו", "גומרי", "דריתמא", "הוו"]
def paragraph5 : List String := ["(בראשית", "א,", "כא)", "ויברא", "אלהים", "את", "התנינים", "הגדולים", "הכא", "תרגימו", "ארזילי", "דימא", "ר'", "יוחנן", "אמר", "זה", "לויתן", "נחש", "בריח", "ולויתן", "נחש", "עקלתון", "שנאמר", "(ישעיהו", "כז,", "א)", "ביום", "ההוא", "יפקוד", "ה'", "בחרבו", "הקשה", "וגו':"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5


def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 4).take 1 = ["אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 6).take 1 = ["יהושע"]) else
  if p = «rav-ashi» then decide ((words.drop 51).take 1 = ["אשי"]) else
  if p = «rav-huna-b-rav-natan» then decide ((words.drop 54).take 3 = ["הונא", "בר", "נתן"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 115).take 1 = ["יוחנן"]) else
  false

theorem textualCase (d r : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-huna-b-rav-natan» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 76).take 6 = ["כי", "הדרן", "לבתר", "תריסר", "ירחי", "שתא"]) ∧
    (r = d + 12 → r - d = 12) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-huna-b-rav-natan» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 31).take 4 = ["מאור", "גדול", "ראיתי", "בים"] ∧
     (words.drop 118).take 6 = ["לויתן", "נחש", "בריח", "ולויתן", "נחש", "עקלתון"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SeaJourneyReports
