import VerifiedTalmud.Catalog
/-! 110a:1, 110a:14, 110a:17. Following Rav Pappa, service under difficulty may still be valid while eating under compulsion does not qualify. Track valid authority to delegate and allocation to the watch in the case of age or illness. The first baraita identifies asham with principal, leaving the ram separate. Under Rava’s application to restitution for robbery of a convert, both daylight and an undivided payment are needed. The baraita draws on the principal and additional fifth in the parallel verse. Among the proposed referents, the principal plus fifth reading excludes the competing theft schedule. -/
namespace Talmud.ThePriestsShareAndThePrincipal
open Catalog

def paragraph1 : List String := ["ואם", "היה", "זקן", "או", "חולה", "נותנה", "לכל", "כהן", "שירצה", "ועבודתה", "ועורה", "לאנשי", "משמר"]
def paragraph14 : List String := ["כשהוא", "אומר", "מלבד", "איל", "הכפורים", "הוי", "אומר", "אשם", "זה", "קרן"]
def paragraph17 : List String := ["תניא", "אידך", "אשם", "זה", "קרן", "המושב", "זה", "חומש", "ובגזל", "הגר", "הכתוב", "מדבר", "או", "אינו", "אלא", "המושב", "זה", "כפל", "ובגניבת", "הגר", "הכתוב", "מדבר", "כשהוא", "אומר", "והשיב", "את", "אשמו", "בראשו", "וחמישיתו", "הרי", "בממון", "המשתלם", "בראש", "הכתוב", "מדבר"]
def context110ap3 : List String := ["אמר", "רב", "פפא", "שיכול", "לעשות", "על", "ידי", "הדחק", "עבודה", "דכי", "עביד", "ליה", "ע\"י", "הדחק", "עבודה", "היא", "ומשוי", "שליח", "אכילה", "דכי", "אכיל", "על", "ידי", "הדחק", "אכילה", "גסה", "היא", "ואכילה", "גסה", "לאו", "כלום", "הוא", "משום", "הכי", "עבודתה", "ועורה", "לאנשי", "משמר"]
def context110ap13 : List String := ["ולמאי", "נפקא", "מינה", "לאפוקי", "מדרבא", "דאמר", "רבא", "גזל", "הגר", "שהחזירו", "בלילה", "לא", "יצא", "החזירו", "חצאין", "לא", "יצא", "מ\"ט", "אשם", "קרייה", "רחמנא"]
def context109bp16 : List String := ["ומניין", "שעבודתה", "ועורה", "שלו", "תלמוד", "לומר", "(במדבר", "ה,", "י)", "ואיש", "את", "קדשיו", "לו", "יהיו", "הא", "כיצד", "אם", "היה", "בעל", "מום", "נותנה", "לכהן", "שבאותו", "משמר", "ועבודתה", "ועורה", "שלו"]
def context110ap12 : List String := ["גמ׳", "ת\"ר", "אשם", "זה", "קרן", "המושב", "זה", "חומש", "או", "אינו", "אלא", "אשם", "זה", "איל"]
def context110ap18 : List String := ["גופא", "אמר", "רבא", "גזל", "הגר", "שהחזירו", "בלילה", "לא", "יצא", "החזירוהו", "חצאין", "לא", "יצא", "מאי", "טעמא", "אשם", "קרייה", "רחמנא"]
def words : List String := paragraph1 ++ paragraph14 ++ paragraph17

inductive Referent where
  | principal | ram | fifth | double
  deriving DecidableEq
def allocation (canServe canEat : Bool) := (canServe, !canEat)
def fits (a b : Referent) := a = .principal ∧ b = .fifth
def timely (day whole : Bool) := day && whole

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context110ap3.drop 0).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «rava» then decide ((context110ap13.drop 5).take 2 = ["דאמר", "רבא"]) else
  false

theorem frailty (serves eats : Bool) :
    (inPassage «rav-pappa» = true ∧
     (context109bp16.drop 16).take 8 = ["אם", "היה", "בעל", "מום", "נותנה", "לכהן", "שבאותו", "משמר"] ∧
     (words.drop 0).take 13 = ["ואם", "היה", "זקן", "או", "חולה", "נותנה", "לכל", "כהן", "שירצה", "ועבודתה", "ועורה", "לאנשי", "משמר"]) ∧
    (allocation serves eats = (true,true) ↔ serves = true ∧ eats = false) := by
  refine ⟨by decide, ?_⟩
  cases serves <;> cases eats <;> decide

theorem ram (day whole : Bool) :
    (inPassage «rava» = true ∧
     (context110ap12.drop 2).take 12 = ["אשם", "זה", "קרן", "המושב", "זה", "חומש", "או", "אינו", "אלא", "אשם", "זה", "איל"] ∧
     (context110ap18.drop 9).take 4 = ["החזירוהו", "חצאין", "לא", "יצא"] ∧
     (words.drop 15).take 8 = ["מלבד", "איל", "הכפורים", "הוי", "אומר", "אשם", "זה", "קרן"]) ∧
    (¬ fits .ram .fifth ∧ (timely day whole = true ↔ day = true ∧ whole = true)) := by
  refine ⟨by decide, ?_⟩
  simp [fits, timely]

theorem fifth :
    ((words.drop 25).take 6 = ["אשם", "זה", "קרן", "המושב", "זה", "חומש"] ∧
     (words.drop 35).take 6 = ["או", "אינו", "אלא", "המושב", "זה", "כפל"] ∧
     (words.drop 52).take 6 = ["הרי", "בממון", "המשתלם", "בראש", "הכתוב", "מדבר"]) ∧
    (fits .principal .fifth ∧ ¬ fits .principal .double ∧ ¬ fits .fifth .principal) := by
  refine ⟨by decide, ?_⟩
  simp [fits]

end Talmud.ThePriestsShareAndThePrincipal
