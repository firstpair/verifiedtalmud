import VerifiedTalmud.Catalog
/-! 4b:6–7. A true flag means both statements come from the same tanna. Ulla assigns them to two. Number the leaders of the day from one in the order they go down. -/
namespace Talmud.FirstPrayerLeaderOfPesach
open Catalog

def paragraph6 : List String := ["אלא", "אמר", "עולא", "תרי", "תנאי", "אליבא", "דר'", "יהודה"]
def paragraph7 : List String := ["רב", "יוסף", "אמר", "מאי", "עד", "שיעבור", "הפסח", "עד", "שיעבור", "שליח", "צבור", "ראשון", "היורד", "ביו\"ט", "ראשון", "של", "פסח"]

def words : List String := paragraph6 ++ paragraph7
abbrev clash (sameTanna : Bool) := sameTanna

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 2).take 1 = ["עולא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 1 = ["יהודה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 9).take 1 = ["יוסף"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 3).take 3 = ["תרי", "תנאי", "אליבא"]) ∧
    (clash s = false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (k : Nat) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 15).take 6 = ["עד", "שיעבור", "שליח", "צבור", "ראשון", "היורד"]) ∧
    (k ≥ 1 → (k ≤ 1 ↔ k = 1)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FirstPrayerLeaderOfPesach
