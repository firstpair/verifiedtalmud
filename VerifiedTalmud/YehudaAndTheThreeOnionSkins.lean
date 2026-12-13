import VerifiedTalmud.Catalog
/-! 119b:3. Number the layers from inside out starting with zero. Only the middle layer changes its contribution to the measure when perforated. The intact and perforated outcomes distinguish all three layers. Neither observation alone yields three different answers. -/
namespace Talmud.YehudaAndTheThreeOnionSkins
open Catalog

def words : List String := ["והתנן", "רבי", "יהודה", "אומר", "שלש", "קליפות", "בבצל", "פנימית", "בין", "שלמה", "בין", "קדורה", "מצטרפת", "אמצעית", "שלמה", "מצטרפת", "קדורה", "אין", "מצטרפת", "חיצונה", "בין", "כך", "ובין", "כך", "טהורה"]

def joins (layer : Nat) (intact : Bool) := decide (layer = 0) || (decide (layer = 1) && intact)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (i : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 6 = ["פנימית", "בין", "שלמה", "בין", "קדורה", "מצטרפת"] ∧
     (words.drop 13).take 6 = ["אמצעית", "שלמה", "מצטרפת", "קדורה", "אין", "מצטרפת"] ∧
     (words.drop 19).take 6 = ["חיצונה", "בין", "כך", "ובין", "כך", "טהורה"]) ∧
    (joins i true ≠ joins i false ↔ i = 1) := by
  refine ⟨by decide, ?_⟩
  simp [joins]; grind

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 3 = ["שלש", "קליפות", "בבצל"] ∧
     (words.drop 13).take 3 = ["אמצעית", "שלמה", "מצטרפת"] ∧
     (words.drop 19).take 6 = ["חיצונה", "בין", "כך", "ובין", "כך", "טהורה"]) ∧
    (let l := List.range 3; (l.map (fun i => (joins i true, joins i false))).eraseDups.length = 3 ∧ (l.map (fun i => joins i true)).eraseDups.length = 2 ∧ (l.map (fun i => joins i false)).eraseDups.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YehudaAndTheThreeOnionSkins
