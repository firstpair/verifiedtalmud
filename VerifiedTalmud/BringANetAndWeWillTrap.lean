import VerifiedTalmud.Catalog
/-! 24a:12. Rav Yosef reports Rav Yehuda, who reports Shmuel. One about which a person says, bring a net and we will trap it. Such an animal may not be taken from the enclosure on a Festival. -/
namespace Talmud.BringANetAndWeWillTrap
open Catalog

def words : List String := ["זה", "הכלל", "כל", "המחוסר", "צידה", "וכו':", "היכי", "דמי", "מחוסר", "צידה", "אמר", "רב", "יוסף", "אמר", "רב", "יהודה", "אמר", "שמואל", "כל", "שאומר", "הבא", "מצודה", "ונצודנו"]

abbrev heardFrom (p : Person) : Option Person := if p = «rav-yosef-b-chiyya» then some «rav-yehudah-b-yechezkel» else if p = «rav-yehudah-b-yechezkel» then some «shmuel-(amora)» else none
abbrev mayTake (inEnclosure needsNet : Bool) := inEnclosure && !needsNet

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 10).take 3 = ["אמר", "רב", "יוסף"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 13).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 16).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 8 = ["אמר", "רב", "יוסף", "אמר", "רב", "יהודה", "אמר", "שמואל"]) ∧
    (heardFrom «rav-yosef-b-chiyya» = some «rav-yehudah-b-yechezkel» ∧ heardFrom «rav-yehudah-b-yechezkel» = some «shmuel-(amora)») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 18).take 5 = ["כל", "שאומר", "הבא", "מצודה", "ונצודנו"]) ∧
    (mayTake true n = true ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.BringANetAndWeWillTrap
