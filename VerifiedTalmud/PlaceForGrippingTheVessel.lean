import VerifiedTalmud.Catalog
/-! 22b:16. Rav Yehuda (ben Yeḥezkel) said in Shmuel’s name: where one grips the vessel, as in Ruth 2:14; flags: held there, fingers dipped there. Rabbi Asi (rabbi-assi) said in Rabbi Yoḥanan’s name: where the fastidious dip their fingers. -/
namespace Talmud.PlaceForGrippingTheVessel
open Catalog

def words : List String := ["ובית", "הצביטה", "וכו':", "מאי", "בית", "הצביטה", "א\"ר", "יהודה", "אמר", "שמואל", "מקום", "שצובטו", "וכן", "הוא", "אומר", "(רות", "ב,", "יד)", "ויצבט", "לה", "קלי", "רבי", "אסי", "א\"ר", "יוחנן", "מקום", "שנקיי", "הדעת", "צובעין"]

abbrev gripZone (heldThere : Bool) (dipThere : Bool) (assiView : Bool) : Bool := if assiView then dipThere else heldThere

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 7).take 1 = ["יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 9).take 1 = ["שמואל"]) else
  if p = «rabbi-assi» then decide ((words.drop 21).take 2 = ["רבי", "אסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 24).take 1 = ["יוחנן"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 2 = ["מקום", "שצובטו"]) ∧
    (gripZone a b false = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 25).take 4 = ["מקום", "שנקיי", "הדעת", "צובעין"]) ∧
    (gripZone a b true = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.PlaceForGrippingTheVessel
