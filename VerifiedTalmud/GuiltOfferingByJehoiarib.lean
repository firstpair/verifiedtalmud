import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 111a:5–7. The watch of Joiarib offered the animal early. Count that offering and the replacement assigned to Jedaiah. The flags mark the hide and the meat. Rava limits their gain to the hide. -/
namespace Talmud.GuiltOfferingByJehoiarib
open Catalog

def paragraph5 : List String := ["תניא", "אמר", "רבי", "לדברי", "רבי", "יהודה", "אם", "קדמו", "בני", "יהויריב", "והקריבו", "את", "האשם", "יחזור", "ויביא", "אשם", "אחר", "ויקריבוהו", "בני", "ידעיה", "וזכו", "הללו", "במה", "שבידן"]
def paragraph6 : List String := ["אמרי", "למאי", "חזי", "אשם", "פסול", "הוא", "אמר", "רבא", "לעורו"]
def paragraph7 : List String := ["תניא", "אמר", "רבי", "לדברי", "רבי", "יהודה", "אם", "קיים", "אשם", "יחזיר", "אשם", "אצל", "כסף"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev gain (hide meat : Bool) := hide && !meat

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 1).take 2 = ["אמר", "רבי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 2 = ["רבי", "יהודה"]) else
  if p = «rava» then decide ((words.drop 30).take 2 = ["אמר", "רבא"]) else
  if p = «yehoyariv» then decide ((words.drop 9).take 1 = ["יהויריב"]) else
  if p = «watch-of-jedaiah» then decide ((words.drop 19).take 1 = ["ידעיה"]) else
  false

theorem textualCase (e r : Nat) :
    (inPassage «yehoyariv» = true ∧
     inPassage «watch-of-jedaiah» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rava» = true ∧
     (words.drop 13).take 7 = ["יחזור", "ויביא", "אשם", "אחר", "ויקריבוהו", "בני", "ידעיה"]) ∧
    (e = 1 → r = 1 → e + r = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (h : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rava» = true ∧
     (words.drop 27).take 6 = ["אשם", "פסול", "הוא", "אמר", "רבא", "לעורו"]) ∧
    (gain h false = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.GuiltOfferingByJehoiarib
