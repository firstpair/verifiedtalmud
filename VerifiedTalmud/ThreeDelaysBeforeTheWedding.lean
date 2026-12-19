import VerifiedTalmud.Catalog
/-! 2a:7–11. Use the wedding schedule reported by Rav Yehuda in Shmuel’s name as the uncontrollable delay. The first account extends the exemption. In the alternative chain the first switch limits it to the enactment. Trace only the branch that makes him liable during his own illness and then assigns her illness to his risk. Expected onset remains outside. The final switch represents the unresolved comparison at this point. -/
namespace Talmud.ThreeDelaysBeforeTheWedding
open Catalog

def paragraph7 : List String := ["לפיכך", "חלה", "הוא", "או", "שחלתה", "היא", "או", "שפירסה", "נדה", "אינו", "מעלה", "לה", "מזונות"]
def paragraph8 : List String := ["ואיכא", "דבעי", "לה", "מיבעיא", "חלה", "הוא", "מהו", "התם", "טעמא", "מאי", "משום", "דאניס", "והכא", "נמי", "הא", "אניס", "או", "דלמא", "התם", "אניס", "בתקנתא", "דתקינו", "ליה", "רבנן", "הכא", "לא"]
def paragraph9 : List String := ["ואם", "תמצי", "לומר", "חלה", "הוא", "מעלה", "לה", "מזונות", "חלתה", "היא", "מהו", "מצי", "אמר", "לה", "אנא", "הא", "קאימנא", "או", "דלמא", "מציא", "אמרה", "ליה", "נסתחפה", "שדהו"]
def paragraph10 : List String := ["ואם", "תמצי", "לומר", "אמרה", "ליה", "נסתחפה", "שדהו", "פירסה", "נדה", "מהו"]
def paragraph11 : List String := ["בשעת", "ווסתה", "לא", "תיבעי", "לך"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
def context2ap5 : List String := ["אלא", "אי", "איתמר", "הכי", "איתמר", "אמר", "רב", "יהודה", "אמר", "שמואל", "מפני", "מה", "אמרו", "בתולה", "נשאת", "ליום", "הרביעי", "שאם", "היה", "לו", "טענת", "בתולים", "היה", "משכים", "לב\"ד", "ותינשא", "באחד", "בשבת", "שאם", "היה", "לו", "טענת", "בתולים", "היה", "משכים", "לבית", "דין", "שקדו", "חכמים", "על", "תקנת", "בנות", "ישראל", "שיהא", "טורח", "בסעודה", "שלשה", "ימים", "אחד", "בשבת", "ושני", "בשבת", "ושלישי", "בשבת", "וברביעי", "כונסה"]
def context2ap6 : List String := ["ועכשיו", "ששנינו", "שקדו", "אותה", "ששנינו", "הגיע", "זמן", "ולא", "נישאו", "אוכלות", "משלו", "ואוכלות", "בתרומה", "הגיע", "זמן", "באחד", "בשבת", "מתוך", "שאינו", "יכול", "לכנוס", "אינו", "מעלה", "לה", "מזונות"]
def context2bp1 : List String := ["דלא", "מציא", "אמרה", "ליה", "נסתחפה", "שדהו", "כי", "תיבעי", "לך", "שלא", "בשעת", "ווסתה", "מאי", "כיון", "דלא", "בשעת", "ווסתה", "הויא", "מציא", "אמרה", "ליה", "נסתחפה", "שדהו", "או", "דלמא", "כיון", "דאיכא", "נשי", "דקא", "משנייא", "ווסתייהו", "כשעת", "ווסתה", "דמי"]
inductive Delay where
  | schedule | groom | bride | regular | unexpected
  deriving DecidableEq
def owed (illness brideRisk variation : Bool) : Delay → Bool
  | .schedule | .regular => false
  | .groom => illness
  | .bride => illness && brideRisk
  | .unexpected => illness && brideRisk && variation
def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context2ap5.drop 5).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((context2ap5.drop 8).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase (b v : Bool) (d : Delay) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 13 = ["לפיכך", "חלה", "הוא", "או", "שחלתה", "היא", "או", "שפירסה", "נדה", "אינו", "מעלה", "לה", "מזונות"] ∧
     (words.drop 31).take 8 = ["התם", "אניס", "בתקנתא", "דתקינו", "ליה", "רבנן", "הכא", "לא"]) ∧
    (((context2ap6.drop 17).take 8 = ["מתוך", "שאינו", "יכול", "לכנוס", "אינו", "מעלה", "לה", "מזונות"]) ∧ (owed false b v d = false ∧ (owed true b v .groom ≠ owed true b v .schedule))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> cases v <;> cases d <;> decide

theorem consequence (g b v : Bool) :
    ((words.drop 47).take 3 = ["חלתה", "היא", "מהו"] ∧
     (words.drop 61).take 2 = ["נסתחפה", "שדהו"] ∧
     (words.drop 70).take 3 = ["פירסה", "נדה", "מהו"] ∧
     (words.drop 73).take 5 = ["בשעת", "ווסתה", "לא", "תיבעי", "לך"]) ∧
    (((context2bp1.drop 0).take 6 = ["דלא", "מציא", "אמרה", "ליה", "נסתחפה", "שדהו"] ∧ (context2bp1.drop 6).take 7 = ["כי", "תיבעי", "לך", "שלא", "בשעת", "ווסתה", "מאי"]) ∧ (owed g b v .unexpected ≠ owed g b v .regular ↔ g = true ∧ b = true ∧ v = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases g <;> cases b <;> cases v <;> decide

end Talmud.ThreeDelaysBeforeTheWedding
