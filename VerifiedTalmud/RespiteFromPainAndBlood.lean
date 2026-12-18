import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 37b:11–14. The case is a respite from both pain and blood. The second view is the one the text attributes to Rabbi Ḥanina, whom the model does not identify. The flags record that the pain ceased and that the bleeding ceased. -/
namespace Talmud.RespiteFromPainAndBlood
open Catalog

def paragraph11 : List String := ["איבעיא", "להו", "שפתה", "מזה", "ומזה", "מהו", "רב", "חסדא", "אמר", "טמאה", "רבי", "חנינא", "אמר", "טהורה"]
def paragraph12 : List String := ["א\"ר", "חנינא", "משל", "למלך", "שיצא", "וחיילותיו", "לפניו", "בידוע", "שחיילותיו", "של", "מלך", "הן"]
def paragraph13 : List String := ["ורב", "חסדא", "אמר", "כל", "שכן", "דבעי", "נפיש", "חיילות", "טפי"]
def paragraph14 : List String := ["תנן", "רבי", "יהושע", "אומר", "לילה", "ויום", "כלילי", "שבת", "ויומו", "ששפתה", "מן", "הצער", "ולא", "מן", "הדם", "טעמא", "דמן", "הצער", "ולא", "מן", "הדם", "הא", "מזה", "ומזה", "טהורה", "תיובתא", "דרב", "חסדא"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev hisdaPure (_respite : Bool) := false
abbrev otherPure (_respite : Bool) := true
abbrev mishnahCase (pain blood : Bool) := pain && !blood

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 7).take 1 = ["חסדא"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 36).take 2 = ["רבי", "יהושע"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((paragraph11.drop 10).take 4 = ["רבי", "חנינא", "אמר", "טהורה"]) else
  false

theorem textualCase (x : Bool) :
    (participant «rabbi-chanina-b-chama» = true) ∧
    ((inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 6).take 8 = ["רב", "חסדא", "אמר", "טמאה", "רבי", "חנינא", "אמר", "טהורה"]) ∧
    (hisdaPure x ≠ otherPure x)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (p b : Bool) :
    (participant «rabbi-chanina-b-chama» = true) ∧
    ((inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 44).take 6 = ["ששפתה", "מן", "הצער", "ולא", "מן", "הדם"]) ∧
    (mishnahCase p b = true ↔ p = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> cases b <;> decide

end Talmud.RespiteFromPainAndBlood
