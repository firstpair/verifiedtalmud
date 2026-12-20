import VerifiedTalmud.Catalog
/-! 70b:7, 70b:8–9, 70b:12, 70b:13. Apply the baraita to the case without prior rental. With no operative renunciation a change of residents alone leaves the initial restriction intact. In Rava’s question Rav Naḥman includes an heir in the procedure. The school of Shmuel restricts it. Compare an otherwise eligible original party and the corresponding heir. In the proposed response, prohibition describes the state before the act. A valid renunciation changes exactly those cases that began with a restriction. Follow the new objection through its later interpretation. For an actual acquirer use the possibility of acquiring before dark as the decisive condition. The two times of death therefore lead to different results despite the same time of possession. -/
namespace Talmud.TheHeirAndRenunciationOnShabbat
open Catalog

def paragraph7 : List String := ["זה", "הכלל", "לאתויי", "מאי", "לאתויי", "מת", "נכרי", "בשבת"]
def paragraph8 : List String := ["וקתני", "חוץ", "ממבטל", "רשות", "איהו", "אין", "יורש", "לא"]
def paragraph9 : List String := ["אימא", "חוץ", "מתורת", "ביטול", "רשות"]
def paragraph12 : List String := ["אמאי", "אוסר", "ניבטיל", "מאי", "אוסר", "נמי", "דקתני", "עד", "שיבטל"]
def paragraph13 : List String := ["תא", "שמע", "ישראל", "וגר", "שרויין", "במגורה", "אחת", "ומת", "גר", "מבעוד", "יום"]
def context70ap21 : List String := ["בעא", "מיניה", "רבא", "מרב", "נחמן", "יורש", "מהו", "שיבטל", "רשות"]
def context70bp3 : List String := ["א\"ל", "אני", "אומר", "מבטל", "והני", "דבי", "שמואל", "תנו", "אין", "מבטל", "איתיביה", "זה", "הכלל", "כל", "שמותר", "למקצת", "שבת", "הותר", "לכל", "השבת", "וכל", "שנאסר", "למקצת", "שבת", "נאסר", "לכל", "השבת", "חוץ", "ממבטל", "רשות"]
def context70bp6 : List String := ["כל", "שנאסר", "למקצת", "שבת", "נאסר", "לכל", "השבת", "כולה", "כגון", "שני", "בתים", "בשני", "צידי", "רה\"ר", "והקיפום", "נכרים", "מחיצה", "בשבת"]
def context70bp10 : List String := ["איתיביה", "אחד", "מבני", "חצר", "שמת", "והניח", "רשותו", "לאחד", "מן", "השוק", "מבעוד", "יום", "אוסר", "משחשיכה", "אינו", "אוסר"]
def context71ap1 : List String := ["אע\"פ", "שהחזיק", "ישראל", "אחר", "בנכסיו", "אוסר", "משחשיכה", "אע\"פ", "שלא", "החזיק", "ישראל", "אחר", "אינו", "אוסר"]
def context71ap6 : List String := ["אמר", "רב", "פפא", "אימא", "אע\"פ", "שהחזיק", "והא", "אע\"פ", "שלא", "החזיק", "קתני", "ה\"ק", "אע\"פ", "שהחזיק", "משחשיכה", "כיון", "דלא", "הוה", "ליה", "להחזיק", "מבעוד", "יום", "אינו", "אוסר"]
def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph12 ++ paragraph13

def blocked (initialBars relinquishedNow : Bool) := initialBars && !relinquishedNow
def eligible (includeHeir originalPerson : Bool) := originalPerson || includeHeir
def acquired (opportunity tookPossession : Bool) := opportunity && tookPossession

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((context70ap21.drop 3).take 2 = ["מרב", "נחמן"]) else
  if p = «rava» then decide ((context70ap21.drop 2).take 1 = ["רבא"]) else
  if p = «shmuel-(amora)» then decide ((context70bp3.drop 5).take 2 = ["דבי", "שמואל"]) else
  false

theorem continuity (startBar : Bool) :
    ((context70bp6.drop 0).take 8 = ["כל", "שנאסר", "למקצת", "שבת", "נאסר", "לכל", "השבת", "כולה"] ∧
     (words.drop 4).take 4 = ["לאתויי", "מת", "נכרי", "בשבת"]) ∧
    (blocked startBar false = startBar ∧ blocked true false = true) := by
  refine ⟨by decide, ?_⟩
  cases startBar <;> decide

theorem scope (originalParty : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 12).take 4 = ["איהו", "אין", "יורש", "לא"] ∧
     (words.drop 16).take 5 = ["אימא", "חוץ", "מתורת", "ביטול", "רשות"]) ∧
    (eligible true originalParty ≠ eligible false originalParty ↔ originalParty = false) := by
  refine ⟨by decide, ?_⟩
  cases originalParty <;> decide

theorem beforeRenunciation (p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (context70bp10.drop 10).take 6 = ["מבעוד", "יום", "אוסר", "משחשיכה", "אינו", "אוסר"] ∧
     (words.drop 24).take 6 = ["מאי", "אוסר", "נמי", "דקתני", "עד", "שיבטל"]) ∧
    (blocked p false ≠ blocked p true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem opportunity (early : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (context71ap1.drop 0).take 6 = ["אע\"פ", "שהחזיק", "ישראל", "אחר", "בנכסיו", "אוסר"] ∧
     (context71ap6.drop 15).take 9 = ["כיון", "דלא", "הוה", "ליה", "להחזיק", "מבעוד", "יום", "אינו", "אוסר"] ∧
     (words.drop 32).take 9 = ["ישראל", "וגר", "שרויין", "במגורה", "אחת", "ומת", "גר", "מבעוד", "יום"]) ∧
    (acquired early true = early ∧ acquired true true ≠ acquired false true) := by
  refine ⟨by decide, ?_⟩
  cases early <;> decide

end Talmud.TheHeirAndRenunciationOnShabbat
