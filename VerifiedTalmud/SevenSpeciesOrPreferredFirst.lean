import VerifiedTalmud.Catalog
/-! 41a:2. The flags record Rabbi Yehuda’s view, that the food is of the seven species, and that it is the one he prefers. Ulla limits the dispute to foods with the same blessing. The Rabbis bless the preferred food first even when it is not of the seven species. -/
namespace Talmud.SevenSpeciesOrPreferredFirst
open Catalog

def words : List String := ["היו", "לפניו", "מינין", "הרבה", "כו':", "אמר", "עולא", "מחלוקת", "בשברכותיהן", "שוות", "דרבי", "יהודה", "סבר", "מין", "שבעה", "עדיף", "ורבנן", "סברי", "מין", "חביב", "עדיף", "אבל", "בשאין", "ברכותיהן", "שוות", "ד\"ה", "מברך", "על", "זה", "וחוזר", "ומברך", "על", "זה"]

abbrev blessFirst (yehudaView isSevenSpecies isPreferred : Bool) := if yehudaView then isSevenSpecies else isPreferred

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 5).take 3 = ["אמר", "עולא", "מחלוקת"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 10).take 3 = ["דרבי", "יהודה", "סבר"]) else
  false

theorem textualCase (s p : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 3 = ["מין", "שבעה", "עדיף"]) ∧
    (blessFirst true s p = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

theorem consequence  :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 16).take 5 = ["ורבנן", "סברי", "מין", "חביב", "עדיף"]) ∧
    (blessFirst false false true = true ∧ blessFirst true false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SevenSpeciesOrPreferredFirst
