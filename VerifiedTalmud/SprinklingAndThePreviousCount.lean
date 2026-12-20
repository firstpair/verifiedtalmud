import VerifiedTalmud.Catalog
/-! 54a:5, 54a:8–9, 54a:10. Both proposals include sprinkling on day seven. Compare Rabbi Eliezer’s reading of sunset ending that day, already the start of day eight, with the requirement of bringing offerings on day eight favored by the response. Use its continuation to contrast a preserved count with a reset. Keeping prior credit and crediting days spent in a particular condition are separate questions. Restrict to cases requiring this schedule. The subsequent discussion narrows its scope. The two effects can differ by the entire previous count even with the same third and seventh days. -/
namespace Talmud.SprinklingAndThePreviousCount
open Catalog

def paragraph5 : List String := ["ומזה", "בשלישי", "ובשביעי", "וסותר", "וכו':"]
def paragraph8 : List String := ["מתני׳", "אבל", "הסככות", "והפרעות", "ובית", "הפרס"]
def paragraph9 : List String := ["וארץ", "העמים", "והגולל", "והדופק", "ורביעית", "דם", "ואהל", "ורובע", "עצמות", "וכלים", "הנוגעים", "במת", "ובימי", "ספרו", "ובימי", "גמרו", "על", "אלו", "אין", "הנזיר", "מגלח"]
def paragraph10 : List String := ["ומזה", "בשלישי", "ובשביעי"]
def context54ap6 : List String := ["איבעיא", "להו", "הא", "דקתני", "עד", "שיטהר", "בשביעי", "קאי", "עד", "דעביד", "הערב", "שמש", "ומני", "ר\"א", "היא", "או", "דילמא", "בשמיני", "קאי", "ומאי", "עד", "שיטהר", "עד", "שיביא", "קרבנותיו", "ומני", "רבנן", "היא"]
def context54ap7 : List String := ["תא", "שמע", "מדקתני", "סיפא", "מתחיל", "ומונה", "מיד", "הא", "רישא", "מאי", "עד", "שיטהר", "עד", "שיביא", "קרבנותיו", "ומני", "רבנן", "היא", "דאמרי", "נזירות", "דטהרה", "עד", "שמיני", "לא", "חיילא:"]
def context54bp1 : List String := ["ואינו", "סותר", "את", "הקודמים", "ומתחיל", "ומונה", "מיד", "וקרבן", "אין", "לו", "באמת", "אמרו", "ימי", "הזב", "והזבה", "וימי", "הסגרו", "של", "מצורע", "הרי", "אלו", "עולין", "לו:"]
def context54bp5 : List String := ["אלא", "לאו", "משום", "גושא", "לא", "לעולם", "אימא", "לך", "משום", "אוירא", "וכי", "קתני", "אשארא"]
def words : List String := paragraph5 ++ paragraph8 ++ paragraph9 ++ paragraph10

def retained (cancels : Bool) (credit : Nat) := if cancels then 0 else credit
def resumes (afterSunset brought requireOffering : Bool) :=
  afterSunset && (!requireOffering || brought)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context54ap6.drop 12).take 3 = ["ומני", "ר\"א", "היא"]) else
  false

theorem resumption (sun b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (context54ap7.drop 12).take 6 = ["עד", "שיביא", "קרבנותיו", "ומני", "רבנן", "היא"] ∧
     (words.drop 0).take 5 = ["ומזה", "בשלישי", "ובשביעי", "וסותר", "וכו':"]) ∧
    (resumes sun b false ≠ resumes sun b true ↔ sun = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases sun <;> cases b <;> decide

theorem secondList (n : Nat) :
    ((context54bp1.drop 0).take 7 = ["ואינו", "סותר", "את", "הקודמים", "ומתחיל", "ומונה", "מיד"] ∧
     (words.drop 6).take 5 = ["אבל", "הסככות", "והפרעות", "ובית", "הפרס"] ∧
     (words.drop 27).take 5 = ["על", "אלו", "אין", "הנזיר", "מגלח"]) ∧
    (retained false n ≠ retained true n ↔ 0 < n) := by
  refine ⟨by decide, ?_⟩
  unfold retained
  simp <;> omega

theorem sprinkling (n : Nat) :
    ((context54bp1.drop 0).take 7 = ["ואינו", "סותר", "את", "הקודמים", "ומתחיל", "ומונה", "מיד"] ∧
     (context54bp5.drop 10).take 3 = ["וכי", "קתני", "אשארא"] ∧
     (words.drop 32).take 3 = ["ומזה", "בשלישי", "ובשביעי"]) ∧
    (retained false n - retained true n = n ∧ (7:Nat)-3 = 4) := by
  refine ⟨by decide, ?_⟩
  simp [retained]

end Talmud.SprinklingAndThePreviousCount
