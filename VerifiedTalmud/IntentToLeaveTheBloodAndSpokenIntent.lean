import VerifiedTalmud.Catalog
/-! 27a:7–8. The flags mark Rabbi Yehuda’s view and intent to leave the blood for the next day. Only on Rabbi Yehuda’s view does that intent disqualify. The first flag marks that blood placed out of place counts as placed, the second that he stated an improper intent. With silence nothing is disqualified; with speech the offering is. -/
namespace Talmud.IntentToLeaveTheBloodAndSpokenIntent
open Catalog

def paragraph7 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "מידי", "דהוה", "אמחשבת", "הינוח", "ואליבא", "דרבי", "יהודה"]
def paragraph8 : List String := ["ריש", "לקיש", "אמר", "לעולם", "פסול", "ממש", "ושלא", "במקומו", "כמקומו", "דמי", "ולא", "קשיא", "כאן", "שנתן", "בשתיקה", "כאן", "שנתן", "באמירה"]

def words : List String := paragraph7 ++ paragraph8
abbrev hinuach (yehudaView intentToLeave : Bool) := yehudaView && intentToLeave
abbrev disqualifies (misplacedCounts spoken : Bool) := !misplacedCounts || spoken

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 1).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 10).take 2 = ["דרבי", "יהודה"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 12).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 5).take 7 = ["מידי", "דהוה", "אמחשבת", "הינוח", "ואליבא", "דרבי", "יהודה"]) ∧
    (hinuach true true = true ∧ hinuach false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 24).take 6 = ["כאן", "שנתן", "בשתיקה", "כאן", "שנתן", "באמירה"]) ∧
    (disqualifies true false = false ∧ disqualifies true true = true ∧ disqualifies false t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.IntentToLeaveTheBloodAndSpokenIntent
