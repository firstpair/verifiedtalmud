import VerifiedTalmud.Catalog
/-! 45a:11. Use a binary claim with no additional evidence. The potential payer swears and, on doing so, avoids payment. In the model refusal concedes the fixed claim. Compare the ordinary rule with the ordinance reported by Rav Naḥman from Shmuel, later explained by the employer’s distraction. Assume the claim turns solely on the assigned oath. -/
namespace Talmud.TheOrdinaryOathAndTheWorker
open Catalog

def words : List String := ["גמ׳", "כל", "הנשבעין", "שבתורה", "נשבעין", "ולא", "משלמין", "מנלן", "דאמר", "קרא", "(שמות", "כב,", "י)", "ולקח", "בעליו", "ולא", "ישלם", "מי", "שעליו", "לשלם", "לו", "שבועה:"]
def context45ap14 : List String := ["אלא", "אמר", "רב", "נחמן", "אמר", "שמואל", "תקנות", "קבועות", "שנו", "כאן", "עקרוה", "רבנן", "לשבועה", "מבעל", "הבית", "ושדיוה", "אשכיר", "משום", "כדי", "חייו", "משום", "כדי", "חייו", "דשכיר", "קנסינן", "ליה", "לבעל", "הבית", "בעל", "הבית", "גופיה", "ניחא", "ליה", "דמשתבע", "שכיר", "ושקיל", "כי", "היכי", "דאיתגרון", "ליה", "פועלין"]
def context45ap15 : List String := ["אדרבה", "שכיר", "ניחא", "ליה", "דלשתבע", "בעל", "הבית", "ונפקע", "כי", "היכי", "דליגריה", "בעל", "הבית", "בעה\"ב", "על", "כורחיה", "אגר", "שכיר", "נמי", "על", "כורחיה", "מיתגר", "אלא", "בעה\"ב", "טרוד", "בפועליו", "הוא"]


def swears (transferToWorker worker : Bool) := transferToWorker == worker
def paid (transferToWorker swore : Bool) := transferToWorker == swore

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((context45ap14.drop 1).take 3 = ["אמר", "רב", "נחמן"]) else
  if p = «shmuel-(amora)» then decide ((context45ap14.drop 4).take 2 = ["אמר", "שמואל"]) else
  false

theorem whoMustSwear (s : Bool) :
    ((words.drop 13).take 4 = ["ולקח", "בעליו", "ולא", "ישלם"] ∧
     (words.drop 17).take 5 = ["מי", "שעליו", "לשלם", "לו", "שבועה:"]) ∧
    (swears false true = false ∧ swears false false = true ∧ (paid false s = true ↔ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem transferOfBurden (w s : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (context45ap14.drop 10).take 7 = ["עקרוה", "רבנן", "לשבועה", "מבעל", "הבית", "ושדיוה", "אשכיר"] ∧
     (context45ap15.drop 22).take 5 = ["אלא", "בעה\"ב", "טרוד", "בפועליו", "הוא"] ∧
     (words.drop 4).take 3 = ["נשבעין", "ולא", "משלמין"]) ∧
    (swears true w ≠ swears false w ∧ paid true s ≠ paid false s) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

end Talmud.TheOrdinaryOathAndTheWorker
