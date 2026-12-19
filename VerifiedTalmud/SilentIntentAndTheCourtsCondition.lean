import VerifiedTalmud.Catalog
/-! 2b:5–16. Ravina recounts Rava’s answer to Rav Pappa. Similar negative wording need not give a sacrifice and a divorce document the same default. If a stated purpose can govern forward or explain an earlier step, even both mixed sequences together fail to establish the result for complete silence. The second sequence may also reflect parallel wording. Rabbi Yosei allows absence of the listed intentions. Assume the court would not recommend an invalid practice to avoid a wrong declaration. This establishes the sacrificial case while leaving room to dispute the evidence about a practice document in the next question. -/
namespace Talmud.SilentIntentAndTheCourtsCondition
open Catalog

def paragraph5 : List String := ["ורמינהי", "כל", "הגט", "שנכתב", "שלא", "לשם", "אשה", "פסול", "וסתמא", "נמי", "פסול"]
def paragraph6 : List String := ["ושני", "זבחים", "בסתם", "לשמן", "עומדין", "אשה", "בסתמא", "לאו", "לגירושין", "עומדת"]
def paragraph7 : List String := ["וזבחים", "בסתמא", "כשירין", "מנלן", "אילימא", "מהא", "דתנן", "כל", "הזבחים", "שנזבחו", "שלא", "לשמן", "כו'", "ולא", "קתני", "שלא", "נזבחו", "לשמן", "גבי", "גט", "נמי", "הקתני", "כל", "הגט", "שנכתב", "שלא", "לשם", "אשה", "פסול", "ולא", "קתני", "שלא", "נכתב", "לשם", "אשה", "פסול"]
def paragraph8 : List String := ["אלא", "מהא", "דתנן", "כיצד", "לשמן", "ושלא", "לשמן", "לשם", "פסח", "ולשם", "שלמים", "טעמא", "דאמר", "לשם", "פסח", "ולשם", "שלמים", "הא", "לשם", "פסח", "וסתמא", "כשר", "אלמא", "סתמן", "כלשמן", "דמי"]
def paragraph9 : List String := ["דילמא", "שאני", "התם", "דאמר", "כל", "העושה", "על", "דעת", "ראשונה", "הוא", "עושה"]
def paragraph10 : List String := ["אלא", "מסיפא", "שלא", "לשמן", "ולשמן", "לשם", "שלמים", "ולשם", "פסח", "טעמא", "דאמר", "לשם", "שלמים", "ולשם", "פסח", "הא", "סתמא", "ולשם", "פסח", "כשר"]
def paragraph11 : List String := ["דילמא", "שאני", "התם", "דאמר", "יוכיח", "סופו", "על", "תחילתו"]
def paragraph12 : List String := ["אי", "נמי", "איידי", "דתנא", "לשמן", "ושלא", "לשמן", "תנא", "נמי", "שלא", "לשמן", "ולשמן"]
def paragraph13 : List String := ["אלא", "מהא", "לשם", "ששה", "דברים", "הזבח", "נזבח", "לשם", "זבח", "לשם", "זובח", "לשם", "שם", "לשם", "אשים", "לשם", "ריח", "לשם", "ניחוח", "והחטאת", "ואשם", "לשם", "חטא"]
def paragraph14 : List String := ["א\"ר", "יוסי", "אף", "מי", "שלא", "היה", "בלבו", "לשם", "אחת", "מכל", "אלו", "כשר", "שתנאי", "בית", "דין", "הוא", "אתנו", "בית", "דין", "דלא", "לימא", "לשמו", "דילמא", "אתי", "למימר", "שלא", "לשמו"]
def paragraph15 : List String := ["אי", "סלקא", "דעתך", "סתמא", "פסול", "קיימי", "בית", "דין", "ומתני", "מילתא", "דמיפסיל", "ביה"]
def paragraph16 : List String := ["וגבי", "גט", "דסתמא", "פסול", "מנלן"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
def context2bp3 : List String := ["אמר", "ליה", "רבינא", "לרב", "פפא", "לא", "הוית", "גבן", "באורתא", "בתחומא", "בי", "חרמך", "דרמי", "רבא", "מילי", "מעלייתא", "אהדדי", "ושני", "להו"]
def context2bp14 : List String := ["א\"ר", "יוסי", "אף", "מי", "שלא", "היה", "בלבו", "לשם", "אחת", "מכל", "אלו", "כשר", "שתנאי", "בית", "דין", "הוא", "אתנו", "בית", "דין", "דלא", "לימא", "לשמו", "דילמא", "אתי", "למימר", "שלא", "לשמו"]
def context2bp17 : List String := ["אילימא", "מהא", "דתנן", "היה", "עובר", "בשוק", "ושמע", "סופרים", "מקרין", "איש", "פלוני", "גירש", "פלונית", "ממקום", "פלוני", "ואמר", "זה", "שמי", "וזה", "שם", "אשתי", "פסול", "לגרש", "בו"]
def context2bp18 : List String := ["דילמא", "כדרב", "פפא", "דאמר", "רב", "פפא", "הכא", "בסופרים", "העשויין", "להתלמד", "עסקינן", "ולא", "איכתוב", "לשום", "כריתות", "כלל"]
inductive Evidence where
  | silence | opening | ending | wrong
  deriving DecidableEq
def inferred (defaultFor forward backward : Bool) : Evidence → Bool
  | .silence => defaultFor
  | .opening => defaultFor || forward
  | .ending => defaultFor || backward
  | .wrong => false
def defensible (approveSilent silentValid : Bool) := !approveSilent || silentValid
def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((context2bp3.drop 2).take 1 = ["רבינא"]) else
  if p = «rav-pappa» then decide ((context2bp3.drop 3).take 2 = ["לרב", "פפא"]) else
  if p = «rava» then decide ((context2bp3.drop 12).take 2 = ["דרמי", "רבא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context2bp14.drop 0).take 2 = ["א\"ר", "יוסי"]) else
  false

theorem textualCase (e : Evidence) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 1).take 7 = ["כל", "הגט", "שנכתב", "שלא", "לשם", "אשה", "פסול"] ∧
     (words.drop 12).take 4 = ["זבחים", "בסתם", "לשמן", "עומדין"] ∧
     (words.drop 34).take 5 = ["ולא", "קתני", "שלא", "נזבחו", "לשמן"] ∧
     (words.drop 74).take 5 = ["הא", "לשם", "פסח", "וסתמא", "כשר"] ∧
     (words.drop 89).take 5 = ["על", "דעת", "ראשונה", "הוא", "עושה"] ∧
     (words.drop 109).take 5 = ["הא", "סתמא", "ולשם", "פסח", "כשר"] ∧
     (words.drop 118).take 4 = ["יוכיח", "סופו", "על", "תחילתו"] ∧
     (words.drop 129).take 5 = ["תנא", "נמי", "שלא", "לשמן", "ולשמן"]) ∧
    (inferred false true true e ≠ inferred true true true e ↔ e = .silence) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (sacrifice document : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 136).take 5 = ["לשם", "ששה", "דברים", "הזבח", "נזבח"] ∧
     (words.drop 159).take 10 = ["אף", "מי", "שלא", "היה", "בלבו", "לשם", "אחת", "מכל", "אלו", "כשר"] ∧
     (words.drop 176).take 3 = ["דלא", "לימא", "לשמו"] ∧
     (words.drop 192).take 4 = ["ומתני", "מילתא", "דמיפסיל", "ביה"] ∧
     (words.drop 196).take 5 = ["וגבי", "גט", "דסתמא", "פסול", "מנלן"]) ∧
    (((context2bp17.drop 15).take 9 = ["ואמר", "זה", "שמי", "וזה", "שם", "אשתי", "פסול", "לגרש", "בו"] ∧ (context2bp18.drop 7).take 9 = ["בסופרים", "העשויין", "להתלמד", "עסקינן", "ולא", "איכתוב", "לשום", "כריתות", "כלל"]) ∧ ((defensible true sacrifice = true ∧ defensible false document = true) ↔ sacrifice = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases sacrifice <;> cases document <;> decide

end Talmud.SilentIntentAndTheCourtsCondition
