import VerifiedTalmud.Catalog
/-! 136a:3. The first flag records that the deed says from today and after death. The second records Rabbi Yehuda’s requirement. Without the requirement the deed is effective either way in this model. -/
namespace Talmud.FromTodayClause
open Catalog

def words : List String := ["מתני׳", "הכותב", "נכסיו", "לבניו", "צריך", "שיכתוב", "מהיום", "ולאחר", "מיתה", "דברי", "רבי", "יהודה", "רבי", "יוסי", "אומר", "אינו", "צריך"]

abbrev valid (clause required : Bool) := clause || !required

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 11).take 1 = ["יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 13).take 1 = ["יוסי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 4).take 8 = ["צריך", "שיכתוב", "מהיום", "ולאחר", "מיתה", "דברי", "רבי", "יהודה"]) ∧
    (valid c true = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 12).take 5 = ["רבי", "יוסי", "אומר", "אינו", "צריך"]) ∧
    (valid c false = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.FromTodayClause
