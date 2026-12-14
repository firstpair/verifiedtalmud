import VerifiedTalmud.Catalog
/-! 69b:10. The first flag selects Rabbi Yosei’s view in the mishna, the second that the grown daughter asks for the money to be given to her husband. Rabbi Yosei lets her have her way; Rabbi Meir has the trustee do as he was charged. Following Rabbi Meir, the trustee ignores her request, so the rulings differ exactly when she asks. -/
namespace Talmud.TrusteeFollowsTheFather
open Catalog

def words : List String := ["איתמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כרבי", "יוסי", "רבא", "אמר", "רב", "נחמן", "הלכה", "כרבי", "מאיר:"]

abbrev giveAsSheAsks (yoseiView sheAsks : Bool) : Bool := yoseiView && sheAsks

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 4 = ["רב", "יהודה", "אמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 3 = ["אמר", "שמואל", "הלכה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 6).take 2 = ["כרבי", "יוסי"]) else
  if p = «rava» then decide ((words.drop 8).take 4 = ["רבא", "אמר", "רב", "נחמן"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 9).take 4 = ["אמר", "רב", "נחמן", "הלכה"]) else
  if p = «rabbi-meir» then decide ((words.drop 13).take 2 = ["כרבי", "מאיר:"]) else
  false

theorem textualCase (y s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 1).take 7 = ["רב", "יהודה", "אמר", "שמואל", "הלכה", "כרבי", "יוסי"]) ∧
    (giveAsSheAsks y s = true ↔ y = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 8).take 7 = ["רבא", "אמר", "רב", "נחמן", "הלכה", "כרבי", "מאיר:"]) ∧
    (giveAsSheAsks false s = false ∧ (giveAsSheAsks false s = giveAsSheAsks true s ↔ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TrusteeFollowsTheFather
