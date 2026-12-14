import VerifiedTalmud.Catalog
/-! 7a:16–17. The flag records that the alley ends in a plaza. Other alleys are assumed to need the usual fixture. Record Abaye’s attribution to Shmuel, addressed to Rav Yosef. -/
namespace Talmud.AlleyEndingInAPlaza
open Catalog

def paragraph16 : List String := ["ומסיים", "בה", "משמיה", "דרב", "יהודה", "אם", "היה", "מבוי", "כלה", "לרחבה", "א\"צ", "כלום"]
def paragraph17 : List String := ["אמר", "ליה", "אביי", "לרב", "יוסף", "הא", "דרב", "יהודה", "דשמואל", "היא"]

def words : List String := paragraph16 ++ paragraph17
abbrev needsFix (endsInPlaza : Bool) := !endsInPlaza
abbrev origin (p : Person) : Option Person := if p = «rav-yehudah-b-yechezkel» then some «shmuel-(amora)» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 3 = ["משמיה", "דרב", "יהודה"]) else
  if p = «abaye» then decide ((words.drop 14).take 1 = ["אביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 15).take 2 = ["לרב", "יוסף"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 20).take 1 = ["דשמואל"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 5 = ["אם", "היה", "מבוי", "כלה", "לרחבה"]) ∧
    (needsFix e = false ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 17).take 5 = ["הא", "דרב", "יהודה", "דשמואל", "היא"]) ∧
    (origin «rav-yehudah-b-yechezkel» = some «shmuel-(amora)») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AlleyEndingInAPlaza
