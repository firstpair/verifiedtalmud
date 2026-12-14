import VerifiedTalmud.Catalog
/-! 69a:3–4. A true flag marks carrying out deliberately. The second flag records that the residents had already taken possession of the alley. -/
namespace Talmud.RenouncingAndCarryingOut
open Catalog

def paragraph3 : List String := ["והתניא", "עד", "שלא", "נתן", "רשותו", "הוציא", "בין", "בשוגג", "בין", "במזיד", "יכול", "לבטל", "דברי", "רבי", "מאיר", "רבי", "יהודה", "אומר", "בשוגג", "יכול", "לבטל", "במזיד", "אינו", "יכול", "לבטל"]
def paragraph4 : List String := ["מי", "שנתן", "רשותו", "והוציא", "בין", "בשוגג", "בין", "במזיד", "אוסר", "דברי", "רבי", "מאיר", "רבי", "יהודה", "אומר", "במזיד", "אוסר", "בשוגג", "אינו", "אוסר", "במה", "דברים", "אמורים", "בשלא", "החזיקו", "בני", "מבוי", "במבוי", "אבל", "החזיקו", "בני", "מבוי", "במבוי", "בין", "בשוגג", "ובין", "במזיד", "אינו", "אוסר:"]

def words : List String := paragraph3 ++ paragraph4
abbrev mayRenounceMeir (deliberate : Bool) := true
abbrev mayRenounceYehuda (deliberate : Bool) := !deliberate
abbrev prohibitsYehuda (deliberate held : Bool) := deliberate && !held

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 12).take 3 = ["דברי", "רבי", "מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 15).take 4 = ["רבי", "יהודה", "אומר", "בשוגג"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 18).take 7 = ["בשוגג", "יכול", "לבטל", "במזיד", "אינו", "יכול", "לבטל"]) ∧
    (mayRenounceMeir d = mayRenounceYehuda d ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d h : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 40).take 5 = ["במזיד", "אוסר", "בשוגג", "אינו", "אוסר"]) ∧
    (prohibitsYehuda d h = true ↔ d = true ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases h <;> decide

end Talmud.RenouncingAndCarryingOut
