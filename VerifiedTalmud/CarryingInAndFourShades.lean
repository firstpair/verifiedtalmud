import VerifiedTalmud.Catalog
/-! 5b:1–3, 5b:6–7. Rav Ashi’s reading, reinforced by Ravina, treats movement as removal from the domain of origin. Reversal preserves crossing in this two-domain model. Preserve the two parent and derivative pairs as written. Rabbi Ḥanina questions fitting these assignments to Rabbi Akiva’s linear ordering. -/
namespace Talmud.CarryingInAndFourShades
open Catalog

def paragraph1 : List String := ["דתנן", "המוציא", "מרשות", "לרשות", "חייב", "מי", "לא", "עסקינן", "דקא", "מעייל", "עיולי", "וקא", "קרי", "ליה", "הוצאה"]
def paragraph2 : List String := ["ודלמא", "קא", "מפיק", "מרשות", "היחיד", "לרשות", "הרבים", "אם", "כן", "ניתני", "המוציא", "מרשות", "היחיד", "לרשות", "הרבים", "מאי", "מרשות", "לרשות", "דאפילו", "מרשות", "הרבים", "לרשות", "היחיד"]
def paragraph3 : List String := ["וקא", "קרי", "לה", "הוצאה", "וטעמא", "מאי", "תנא", "כל", "עקירת", "חפץ", "ממקומו", "הוצאה", "קרי", "לה"]
def paragraph6 : List String := ["מראות", "נגעים", "שנים", "שהן", "ארבעה:", "תנן", "התם", "מראות", "נגעים", "שנים", "שהן", "ארבעה", "בהרת", "עזה", "כשלג", "שניה", "לה", "כסיד", "ההיכל"]
def paragraph7 : List String := ["שאת", "כצמר", "לבן", "שניה", "לה", "כקרום", "ביצה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph6 ++ paragraph7
def context5ap20 : List String := ["והא", "יציאות", "קתני", "אמר", "רב", "אשי", "תנא", "הכנסה", "נמי", "הוצאה", "קרי", "לה", "ממאי"]
def context5bp4 : List String := ["אמר", "רבינא", "מתניתין", "נמי", "דיקא", "דקתני", "יציאות", "שבת", "שתים", "שהן", "ארבע", "בפנים", "ושתים", "שהן", "ארבע", "בחוץ", "וקא", "מפרש", "הכנסה", "שמע", "מינה"]
def context5bp8 : List String := ["א\"ר", "חנינא", "מאן", "תנא", "מראות", "נגעים", "דלא", "כר'", "עקיבא", "דאי", "ר\"ע", "כיון", "דאמר", "זו", "למעלה", "מזו", "וזו", "למעלה", "מזו", "א\"כ", "טיהרת", "סיד", "היכל", "מלצרף"]
def removal (fromHome toHome : Bool) := fromHome != toHome
def shades := [("snow","Temple lime"),("wool","eggshell")]
def pale := shades.map Prod.snd
def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((context5ap20.drop 3).take 3 = ["אמר", "רב", "אשי"]) else
  if p = «ravina-(i)» then decide ((context5bp4.drop 0).take 2 = ["אמר", "רבינא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((context5bp8.drop 0).take 2 = ["א\"ר", "חנינא"]) else
  if p = «rabbi-akiva» then decide ((context5bp8.drop 6).take 3 = ["דלא", "כר'", "עקיבא"]) else
  false

theorem bothWays (a b : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 8).take 3 = ["דקא", "מעייל", "עיולי"] ∧
     (words.drop 33).take 5 = ["דאפילו", "מרשות", "הרבים", "לרשות", "היחיד"] ∧
     (words.drop 45).take 4 = ["כל", "עקירת", "חפץ", "ממקומו"]) ∧
    (removal a b = removal b a ∧ removal a (!a) = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem derivatives  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 67).take 4 = ["שניה", "לה", "כסיד", "ההיכל"] ∧
     (words.drop 74).take 4 = ["שניה", "לה", "כקרום", "ביצה"]) ∧
    (shades.length * 2 = 4 ∧ pale = ["Temple lime","eggshell"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CarryingInAndFourShades
