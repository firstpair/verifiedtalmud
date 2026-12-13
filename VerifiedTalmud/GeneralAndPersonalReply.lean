import VerifiedTalmud.Catalog
/-! 28b:10. The reply to Rav Shmuel bar Yehuda juxtaposes a general permission and a personal prohibition. Reading the last clause as an exception changes the general answer only for the questioner. The model concerns the wording of the exchange. A single undifferentiated answer cannot match both clauses of the reply. This does not decide whether the exception is rhetorical. -/
namespace Talmud.GeneralAndPersonalReply
open Catalog

def words : List String := ["רב", "יהודה", "שרא", "למיכחל", "עינא", "בשבת", "אמר", "להו", "רב", "שמואל", "בר", "יהודה", "מאן", "ציית", "ליהודה", "מחיל", "שבי", "לסוף", "חש", "בעיניה", "שלח", "ליה", "שרי", "או", "אסיר", "שלח", "ליה", "לכ\"ע", "שרי", "לדידך", "אסיר"]

def wordsOfReply (addressee : Bool) := !addressee

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 2 = ["רב", "יהודה"]) else
  if p = «rav-shmuel-b-yehudah» then decide ((words.drop 8).take 4 = ["רב", "שמואל", "בר", "יהודה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-shmuel-b-yehudah» = true ∧
     (words.drop 12).take 5 = ["מאן", "ציית", "ליהודה", "מחיל", "שבי"] ∧
     (words.drop 27).take 4 = ["לכ\"ע", "שרי", "לדידך", "אסיר"]) ∧
    (wordsOfReply a ≠ true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-shmuel-b-yehudah» = true ∧
     (words.drop 20).take 11 = ["שלח", "ליה", "שרי", "או", "אסיר", "שלח", "ליה", "לכ\"ע", "שרי", "לדידך", "אסיר"]) ∧
    (¬ (b = wordsOfReply true ∧ b = wordsOfReply false)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.GeneralAndPersonalReply
