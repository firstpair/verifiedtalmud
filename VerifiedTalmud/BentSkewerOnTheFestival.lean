import VerifiedTalmud.Catalog
/-! 28b:9. Rav Yehuda, citing Shmuel, forbids it. The flags are: bent, the Festival, and repair by hand. It is needed for a skewer that can be straightened by hand: even then it is forbidden. -/
namespace Talmud.BentSkewerOnTheFestival
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "שפוד", "שנרצף", "אסור", "לתקנו", "ביו\"ט", "פשיטא", "לא", "צריכא", "דאע\"ג", "דמפשיט", "בידיה"]

abbrev mayStraighten (bent festival byHand : Bool) := !(bent && festival)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase (f h : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 5 = ["שפוד", "שנרצף", "אסור", "לתקנו", "ביו\"ט"]) ∧
    (mayStraighten true f h = !f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases h <;> decide

theorem consequence (b h : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 11).take 5 = ["לא", "צריכא", "דאע\"ג", "דמפשיט", "בידיה"]) ∧
    (mayStraighten true true true = false ∧ mayStraighten b false h = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases h <;> decide

end Talmud.BentSkewerOnTheFestival
