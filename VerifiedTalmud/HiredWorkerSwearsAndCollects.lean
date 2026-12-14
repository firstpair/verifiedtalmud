import VerifiedTalmud.Catalog
/-! 45a:12–14. The Sages enacted it for him; the model grants it to a hired worker when the enactment applies. The Sages moved the oath from the employer onto the worker; without the enactment the worker does not swear. -/
namespace Talmud.HiredWorkerSwearsAndCollects
open Catalog

def paragraph12 : List String := ["ואלו", "נשבעין", "ונוטלין", "כו':", "מאי", "שנא", "שכיר", "דתקינו", "ליה", "רבנן", "דמשתבע", "ושקיל", "אמר", "רב", "יהודה", "אמר", "שמואל", "הלכות", "גדולות", "שנו", "כאן", "הלכות", "הני", "הלכתא", "נינהו", "אלא", "אימא", "תקנות", "גדולות", "שנו", "כאן"]
def paragraph13 : List String := ["גדולות", "מכלל", "דאיכא", "קטנות"]
def paragraph14 : List String := ["אלא", "אמר", "רב", "נחמן", "אמר", "שמואל", "תקנות", "קבועות", "שנו", "כאן", "עקרוה", "רבנן", "לשבועה", "מבעל", "הבית", "ושדיוה", "אשכיר", "משום", "כדי", "חייו", "משום", "כדי", "חייו", "דשכיר", "קנסינן", "ליה", "לבעל", "הבית", "בעל", "הבית", "גופיה", "ניחא", "ליה", "דמשתבע", "שכיר", "ושקיל", "כי", "היכי", "דאיתגרון", "ליה", "פועלין"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev swearsAndCollects (hiredWorker rabbinicEnactment : Bool) := hiredWorker && rabbinicEnactment
abbrev oathOnWorker (enactment workerClaims : Bool) := enactment && workerClaims

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 12).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 15).take 2 = ["אמר", "שמואל"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 36).take 3 = ["אמר", "רב", "נחמן"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 4).take 8 = ["מאי", "שנא", "שכיר", "דתקינו", "ליה", "רבנן", "דמשתבע", "ושקיל"]) ∧
    (swearsAndCollects true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 45).take 7 = ["עקרוה", "רבנן", "לשבועה", "מבעל", "הבית", "ושדיוה", "אשכיר"]) ∧
    (oathOnWorker true c = c ∧ oathOnWorker false true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.HiredWorkerSwearsAndCollects
