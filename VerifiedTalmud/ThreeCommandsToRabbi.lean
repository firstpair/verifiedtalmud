import VerifiedTalmud.Catalog
/-! 112b:10–12. Count the three: one is your opponent and the other two can be witnesses against you. So Rabbi Yishmael son of Rabbi Yosei instructed Rabbi Yehuda HaNasi. The first flag marks the first night after immersion, the second that her flow was established. Rav applies it even to a Torah-law menstruant, since a discharge may continue. -/
namespace Talmud.ThreeCommandsToRabbi
open Catalog

def paragraph10 : List String := ["אמר", "רב", "פפא", "ביתא", "דאית", "ביה", "שונרא", "לא", "ניעול", "בה", "איניש", "בלא", "מסני", "מאי", "טעמא", "משום", "דשונרא", "קטיל", "לחיויא", "ואכיל", "ליה", "ואית", "ביה", "בחיויא", "גרמי", "קטיני", "ואי", "יתיב", "לה", "גרמא", "דחיויא", "אכרעיה", "לא", "נפיק", "ואסתכן", "ליה", "איכא", "דאמרי", "ביתא", "דלית", "ביה", "שונרא", "לא", "ניעול", "ביה", "איניש", "בהכרא", "מאי", "טעמא", "דילמא", "מיכריך", "ביה", "חויא", "ולא", "ידע", "ומסתכן"]
def paragraph11 : List String := ["ג'", "דברים", "צוה", "ר'", "ישמעאל", "בר'", "יוסי", "את", "רבי", "(מק\"ש", "סימן)", "אל", "תעש", "מום", "בעצמך", "מאי", "היא", "לא", "תיהוי", "לך", "דינא", "בהדי", "תלתא", "דחד", "הוי", "בעל", "דינך", "ותרי", "סהדי", "ואל", "תעמוד", "על", "המקח", "בשעה", "שאין", "לך", "דמים"]
def paragraph12 : List String := ["אשתך", "טבלה", "אל", "תזקק", "לה", "לילה", "הראשונה", "אמר", "רב", "ובנדה", "דאורייתא", "הואיל", "והוחזק", "מעין", "פתוח", "דילמא", "משכה", "זיבה"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev witnessesAgainst (parties litigants : Nat) : Nat := parties - litigants
abbrev avoidRelations (firstNight springOpened : Bool) := firstNight && springOpened

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 4 = ["אמר", "רב", "פפא", "ביתא"]) else
  if p = «rabbi-yishmael-b-yose» then decide ((words.drop 59).take 4 = ["ר'", "ישמעאל", "בר'", "יוסי"]) else
  if p = «rabi» then decide ((words.drop 63).take 2 = ["את", "רבי"]) else
  if p = «rav» then decide ((words.drop 100).take 3 = ["אמר", "רב", "ובנדה"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yishmael-b-yose» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 79).take 6 = ["דחד", "הוי", "בעל", "דינך", "ותרי", "סהדי"]) ∧
    (witnessesAgainst 3 1 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yishmael-b-yose» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 93).take 7 = ["אשתך", "טבלה", "אל", "תזקק", "לה", "לילה", "הראשונה"]) ∧
    (avoidRelations true true = true ∧ avoidRelations false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.ThreeCommandsToRabbi
