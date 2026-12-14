import VerifiedTalmud.Catalog
/-! 105b:1. The first flag marks Rabbi Meir’s view, the second a minor yavam; the mishna giving it effect is Rabbi Meir’s. For the Rabbis (first flag false) the ḥalitza of a minor (second flag true) is nothing. -/
namespace Talmud.MinorsHalitzaAndRabbiMeir
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "זו", "דברי", "ר'", "מאיר", "אבל", "חכמים", "אומרים", "אין", "חליצת", "קטן", "כלום:"]

abbrev minorsHalitzaCounts (followsMeir yavamIsMinor : Bool) := !yavamIsMinor || followsMeir

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "זו"]) else
  if p = «rabbi-meir» then decide ((words.drop 7).take 2 = ["ר'", "מאיר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 5).take 4 = ["זו", "דברי", "ר'", "מאיר"]) ∧
    (minorsHalitzaCounts true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 9).take 7 = ["אבל", "חכמים", "אומרים", "אין", "חליצת", "קטן", "כלום:"]) ∧
    (minorsHalitzaCounts false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MinorsHalitzaAndRabbiMeir
