import VerifiedTalmud.Catalog
/-! 54a:5. Record the principal first and agent second, under the passage’s assumptions for misuse. Following the instructions switches the liability from one to the other. Rav Ḥisda challenges an attribution to Rabbi Akiva. On Abaye’s answer a substitution still requires consultation. Assume approval when consulted and hold the broader food category fixed. -/
namespace Talmud.LiabilityWhenTheAgentSubstitutes
open Catalog

def words : List String := ["תנן", "התם", "השליח", "שעשה", "שליחותו", "בעל", "הבית", "מעל", "לא", "עשה", "שליחותו", "שליח", "מעל"]

def context54ap6 : List String := ["מאן", "תנא", "אמר", "רב", "חסדא", "מתניתין", "דלא", "כרבי", "עקיבא", "דתנן", "כיצד", "אמר", "לו", "תן", "בשר", "לאורחים", "ונתן", "להם", "כבד", "תן", "כבד", "ונתן", "להם", "בשר", "השליח", "מעל", "ואי", "רבי", "עקיבא", "הא", "א\"ר", "עקיבא", "כל", "מילתא", "דמימליך", "עלה", "שליח", "מיניה", "הוא", "למעול", "בעל", "הבית", "ולא", "למעול", "שליח"]
def context54ap7 : List String := ["אמר", "אביי", "אפילו", "תימא", "רבי", "עקיבא"]
def context54bp1 : List String := ["מי", "לא", "מודה", "רבי", "עקיבא", "דצריך", "אימלוכי", "איתמר", "שמעתא", "קמיה", "דרבא", "אמר", "להון", "שפיר", "אמר", "נחמני"]
def liability (followed : Bool) := (followed, !followed)
def follows (substitution consulted : Bool) := !substitution || consulted
def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((context54ap6.drop 3).take 2 = ["רב", "חסדא"]) else
  if p = «rabbi-akiva» then decide ((context54ap6.drop 7).take 2 = ["כרבי", "עקיבא"]) else
  if p = «abaye» then decide ((context54ap7.drop 0).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (f : Bool) :
    ((words.drop 2).take 6 = ["השליח", "שעשה", "שליחותו", "בעל", "הבית", "מעל"] ∧
     (words.drop 8).take 5 = ["לא", "עשה", "שליחותו", "שליח", "מעל"]) ∧
    (liability f = (f,!f) ∧ (liability f).1 ≠ (liability f).2) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 8).take 5 = ["לא", "עשה", "שליחותו", "שליח", "מעל"]) ∧
    (((context54ap6.drop 13).take 6 = ["תן", "בשר", "לאורחים", "ונתן", "להם", "כבד"] ∧ (context54bp1.drop 0).take 7 = ["מי", "לא", "מודה", "רבי", "עקיבא", "דצריך", "אימלוכי"]) ∧ (liability (follows true c) = (false,true) ↔ c = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.LiabilityWhenTheAgentSubstitutes
