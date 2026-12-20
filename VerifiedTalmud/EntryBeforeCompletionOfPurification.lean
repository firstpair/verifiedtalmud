import VerifiedTalmud.Catalog
/-! 27b:5. In the baraita introduced after Rav Ḥisda’s distinction, fix entry to the courtyard. The two flags represent a sin offering and karet. For this case one and only one flag is raised. Under the same intent the person awaiting sunset and the other impure entrant agree with one awaiting the last offering. Pure entrants beyond their own boundaries belong to the next dispute with Rabbi Yehuda, outside this result. -/
namespace Talmud.EntryBeforeCompletionOfPurification
open Catalog

def words : List String := ["דתניא", "מחוסרי", "כפרה", "שנכנסו", "לעזרה", "בשוגג", "חייב", "חטאת", "במזיד", "ענוש", "כרת", "ואין", "צ\"ל", "טבול", "יום", "ושאר", "כל", "הטמאים"]
def context27bp4 : List String := ["והתניא", "גבי", "פרה", "שלא", "לשמן", "פסולות", "שלא", "מכוונות", "כשרות", "אמר", "רב", "חסדא", "ל\"ק", "הא", "רבי", "יהודה", "הא", "רבנן"]
def context27bp6 : List String := ["וטהורים", "שנכנסו", "לפנים", "ממחיצתן", "להיכל", "כולו", "בארבעים", "מבית", "לפרכת", "אל", "פני", "הכפרת", "במיתה", "רבי", "יהודה", "אומר", "כל", "היכל", "כולו", "ומבית", "לפרכת", "בארבעים", "ואל", "פני", "הכפרת", "במיתה"]


inductive Entry where
  | pending | immersed | other | pure
  deriving DecidableEq
def outcomes (state : Entry) (deliberate : Bool) :=
  (state != .pure && !deliberate, state != .pure && deliberate)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((context27bp4.drop 9).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context27bp6.drop 13).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

theorem modes (d : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 1).take 10 = ["מחוסרי", "כפרה", "שנכנסו", "לעזרה", "בשוגג", "חייב", "חטאת", "במזיד", "ענוש", "כרת"]) ∧
    (outcomes .pending d = (!d,d) ∧ (outcomes .pending d).1 ≠ (outcomes .pending d).2) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem extent (s : Entry) (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context27bp6.drop 0).take 4 = ["וטהורים", "שנכנסו", "לפנים", "ממחיצתן"] ∧
     (words.drop 11).take 7 = ["ואין", "צ\"ל", "טבול", "יום", "ושאר", "כל", "הטמאים"]) ∧
    (outcomes s d = outcomes .pending d ↔ s ≠ .pure) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

end Talmud.EntryBeforeCompletionOfPurification
