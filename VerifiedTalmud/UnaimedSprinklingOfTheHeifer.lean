import VerifiedTalmud.Catalog
/-! 27b:4. The first flag selects Rabbi Yehuda’s view, the second says the sprinklings were not for their own sake. Following Rabbi Yehuda, as Rav Ḥisda assigns this baraita, unaimed sprinklings are valid, while those not for their own sake are invalid. The first flag says the baraitot follow the same Tanna, the second that they rule alike. Their rulings differ, and they conflict only if they come from one Tanna; Rav Ḥisda assigns them to Rabbi Yehuda and to the Rabbis. -/
namespace Talmud.UnaimedSprinklingOfTheHeifer
open Catalog

def words : List String := ["והתניא", "גבי", "פרה", "שלא", "לשמן", "פסולות", "שלא", "מכוונות", "כשרות", "אמר", "רב", "חסדא", "ל\"ק", "הא", "רבי", "יהודה", "הא", "רבנן"]

abbrev heiferUnaimedValid (yehudahView notForItsSake : Bool) := yehudahView && !notForItsSake
abbrev baraitotConflict (sameTanna sameRuling : Bool) := sameTanna && !sameRuling

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 9).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 13).take 5 = ["הא", "רבי", "יהודה", "הא", "רבנן"]) else
  false

theorem textualCase (y n : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 6 = ["שלא", "לשמן", "פסולות", "שלא", "מכוונות", "כשרות"]) ∧
    (heiferUnaimedValid y n = true ↔ y = true ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases n <;> decide

theorem consequence (s r : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 5 = ["הא", "רבי", "יהודה", "הא", "רבנן"]) ∧
    (baraitotConflict s r = true ↔ s = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

end Talmud.UnaimedSprinklingOfTheHeifer
