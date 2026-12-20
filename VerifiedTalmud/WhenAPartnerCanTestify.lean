import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 43a:1–3, 43a:5, 43a:6–7, 43a:8–9, 43a:10–11, 43a:12–13, 43a:14. Distinguish words from an effective transfer. Even with a transfer, a creditor’s potential recourse can preserve an interest, as Ravin bar Shmuel reports in Shmuel’s name. Assume an effective transfer and a potential collection. Limit the indemnity to losses caused by the witness’s own obligations. A general warranty can itself create bias. Their use in communal readings survives any private disclaimer. Test this for each prospective judge. Assume the gift buys the communal scroll and that no private benefit survives renunciation apart from hearing it. That use determines the outcome. On the first reading all need public reading. For either wealth class the scroll confers a benefit even when a private gift would reach only the poor. On the literal reading the judges support the poor. A variable payment or an indirect benefit from their improved position can preserve a stake. Rav Pappa assigns each partner one day. Model the promise to reciprocate tomorrow as compensation, with service on distinct days. -/
namespace Talmud.WhenAPartnerCanTestify
open Catalog

def paragraph1 : List String := ["אמאי", "נוגעין", "בעדותן", "הן"]
def paragraph2 : List String := ["הכא", "במאי", "עסקינן", "דכתב", "ליה", "דין", "ודברים", "אין", "לי", "על", "שדה", "זו", "וכי", "כתב", "לו", "מאי", "הוי", "והתניא", "האומר", "לחבירו", "דין", "ודברים", "אין", "לי", "על", "שדה", "זו", "ואין", "לי", "עסק", "בה", "וידי", "מסולקות", "הימנה", "לא", "אמר", "כלום"]
def paragraph3 : List String := ["הכא", "במאי", "עסקינן", "כשקנו", "מידו", "וכי", "קנו", "מידו", "מאי", "הוי", "הרי", "מעמידה", "בפני", "בעל", "חובו"]
def paragraph5 : List String := ["הכא", "במאי", "עסקינן", "דקביל", "עליה", "אחריות", "אחריות", "דמאן", "אי", "נימא", "אחריות", "דעלמא", "כל", "שכן", "דניחא", "ליה", "אלא", "אחריות", "דאתיא", "ליה", "מחמתיה"]
def paragraph6 : List String := ["וכי", "מסלק", "נפשיה", "מיניה", "מי", "מסתלק", "והתניא", "בני", "עיר", "שנגנב", "ספר", "תורה", "שלהן", "אין", "דנין", "בדייני", "אותה", "העיר", "ואין", "מביאין", "ראיה", "מאנשי", "אותה", "העיר", "ואם", "איתא", "ליסלקו", "בי", "תרי", "מינייהו", "ולידיינו"]
def paragraph7 : List String := ["שאני", "ס\"ת", "דלשמיעה", "קאי"]
def paragraph8 : List String := ["תא", "שמע", "האומר", "תנו", "מנה", "לבני", "עירי", "אין", "דנין", "בדייני", "אותה", "העיר", "ואין", "מביאין", "ראיה", "מאנשי", "אותה", "העיר", "אמאי", "ליסלקו", "בי", "תרי", "נפשייהו", "ולידיינו"]
def paragraph9 : List String := ["הכא", "נמי", "בספר", "תורה"]
def paragraph10 : List String := ["ת\"ש", "האומר", "תנו", "מנה", "לעניי", "עירי", "אין", "דנין", "בדייני", "אותה", "העיר", "ואין", "מביאין", "ראיה", "מאנשי", "אותה", "העיר", "ותסברא", "עניים", "שקלי", "דייני", "מיפסלי", "אלא", "אימא", "אין", "דנין", "בדייני", "עניי", "אותה", "העיר", "ואין", "מביאין", "ראיה", "מעניי", "אותה", "העיר", "ואמאי", "לסתלקו", "בי", "תרי", "נפשייהו", "ולידיינו"]
def paragraph11 : List String := ["הכא", "נמי", "בספר", "תורה", "ואמאי", "קרי", "להו", "עניים", "דהכל", "אצל", "ספר", "תורה", "עניים", "הן"]
def paragraph12 : List String := ["ואיבעית", "אימא", "לעולם", "כדקתני", "עניים", "ממש", "ובעניי", "דראמו", "עלייהו", "והיכי", "דמי", "אי", "דקיץ", "להו", "ליתבו", "בי", "תרי", "מינייהו", "מאי", "דקיץ", "להו", "ולידיינו"]
def paragraph13 : List String := ["הכא", "במאי", "עסקינן", "דלא", "קיץ", "להו", "ואיבעית", "אימא", "לעולם", "דקיץ", "להו", "וניחא", "להו", "דכיון", "דרווח", "רווח:"]
def paragraph14 : List String := ["ונעשין", "שומרי", "שכר", "זה", "לזה"]
def context43ap4 : List String := ["דאמר", "רבין", "בר", "שמואל", "משמיה", "דשמואל", "המוכר", "שדה", "לחבירו", "שלא", "באחריות", "אין", "מעיד", "לו", "עליה", "מפני", "שמעמידה", "בפני", "בעל", "חובו"]
def context42bp7 : List String := ["ומעידין", "זה", "לזה"]
def context43bp1 : List String := ["אמאי", "שמירה", "בבעלים", "היא", "אמר", "רב", "פפא", "דאמר", "ליה", "שמור", "לי", "היום", "ואני", "אשמור", "לך", "למחר:"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14

def stake (transferred exposed indemnity : Bool) := !transferred || (exposed && !indemnity)
def communal (renounced hears : Bool) := !renounced || hears
def relief (fixedAssessment betterOff : Bool) := !fixedAssessment || betterOff
def simultaneous (first second : Nat) := first = second

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context43ap4.drop 4).take 2 = ["משמיה", "דשמואל"]) else
  if p = «ravin-b-shmuel» then decide ((context43ap4.drop 0).take 4 = ["דאמר", "רבין", "בר", "שמואל"]) else
  if p = «rav-pappa» then decide ((context43bp1.drop 4).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem renunciation (exposed : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «ravin-b-shmuel» = true ∧
     (context42bp7.drop 0).take 3 = ["ומעידין", "זה", "לזה"] ∧
     (words.drop 1).take 3 = ["נוגעין", "בעדותן", "הן"] ∧
     (words.drop 35).take 6 = ["וידי", "מסולקות", "הימנה", "לא", "אמר", "כלום"] ∧
     (words.drop 51).take 5 = ["הרי", "מעמידה", "בפני", "בעל", "חובו"]) ∧
    (stake false exposed false = true ∧ stake true exposed false = exposed) := by
  refine ⟨by decide, ?_⟩
  cases exposed <;> decide

theorem personalRecourse (personal : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «ravin-b-shmuel» = true ∧
     (words.drop 72).take 5 = ["אלא", "אחריות", "דאתיא", "ליה", "מחמתיה"]) ∧
    ((stake true true personal = false ↔ personal = true)) := by
  refine ⟨by decide, ?_⟩
  cases personal <;> decide

theorem scroll (renounced : Bool) :
    ((words.drop 84).take 6 = ["בני", "עיר", "שנגנב", "ספר", "תורה", "שלהן"] ∧
     (words.drop 108).take 4 = ["שאני", "ס\"ת", "דלשמיעה", "קאי"]) ∧
    (communal renounced true = true) := by
  refine ⟨by decide, ?_⟩
  cases renounced <;> decide

theorem gift (hearing : Bool) :
    ((words.drop 114).take 5 = ["האומר", "תנו", "מנה", "לבני", "עירי"] ∧
     (words.drop 136).take 4 = ["הכא", "נמי", "בספר", "תורה"]) ∧
    (communal true hearing = hearing) := by
  refine ⟨by decide, ?_⟩
  cases hearing <;> decide

theorem meaningOfPoor (poor : Bool) :
    ((words.drop 141).take 5 = ["האומר", "תנו", "מנה", "לעניי", "עירי"] ∧
     (words.drop 190).take 6 = ["דהכל", "אצל", "ספר", "תורה", "עניים", "הן"]) ∧
    ((communal true true ≠ communal true poor ↔ poor = false)) := by
  refine ⟨by decide, ?_⟩
  cases poor <;> decide

theorem actualPoor (fixedAmt gain : Bool) :
    ((words.drop 202).take 3 = ["ובעניי", "דראמו", "עלייהו"] ∧
     (words.drop 221).take 8 = ["דלא", "קיץ", "להו", "ואיבעית", "אימא", "לעולם", "דקיץ", "להו"]) ∧
    ((relief fixedAmt gain = false ↔ fixedAmt = true ∧ gain = false)) := by
  refine ⟨by decide, ?_⟩
  cases fixedAmt <;> cases gain <;> decide

theorem alternateDays (today : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 234).take 5 = ["ונעשין", "שומרי", "שכר", "זה", "לזה"]) ∧
    (¬ simultaneous today (today + 1)) := by
  refine ⟨by decide, ?_⟩
  unfold simultaneous
  omega

end Talmud.WhenAPartnerCanTestify
