import VerifiedTalmud.Catalog
/-! 7b:10. The first flag marks a boat, the second Rabbi Yehuda’s view. Rava limits that view to a boat, so nothing follows for other places. Rabbi Yehuda is the Tanna Rabbi Yehuda bar Ilai. Rava rejects the inference: off a boat (first flag false) Rabbi Yehuda said nothing of the kind. -/
namespace Talmud.BillOfDivorceBroughtByBoat
open Catalog

def words : List String := ["אמר", "רבא", "דילמא", "לא", "היא", "עד", "כאן", "לא", "קאמר", "ר'", "יהודה", "התם", "אלא", "בספינה"]

abbrev likeTheLand (onBoat rYehudaView : Bool) : Bool := onBoat && rYehudaView

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 9).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 12).take 2 = ["אלא", "בספינה"]) ∧
    (likeTheLand true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 2).take 3 = ["דילמא", "לא", "היא"]) ∧
    (likeTheLand false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.BillOfDivorceBroughtByBoat
