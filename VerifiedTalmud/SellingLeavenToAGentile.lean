import VerifiedTalmud.Catalog
/-! 18b:8. The first flag selects Beit Shammai, the second says the leaven will be finished before Pesaḥ, the third that the Jew may still eat leaven. Beit Shammai allow a sale only if the gentile will finish it first. As long as he may eat it he may sell it. Rabbi Yehuda’s view, which begins at the end of this paragraph, is stated in the next one and is not modelled. -/
namespace Talmud.SellingLeavenToAGentile
open Catalog

def words : List String := ["ת\"ר.", "בש\"א", "לא", "ימכור", "אדם", "חמצו", "לנכרי", "אלא", "אם", "כן", "יודע", "בו", "שיכלה", "קודם", "הפסח", "דברי", "ב\"ש", "ובית", "הלל", "אומרים", "כל", "זמן", "שמותר", "לאוכלו", "מותר", "למוכרו", "רבי", "יהודה", "אומר"]

abbrev maySell (shammai consumedBeforePesach permittedToEat : Bool) : Bool := if shammai then consumedBeforePesach else permittedToEat

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 26).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 2).take 13 = ["לא", "ימכור", "אדם", "חמצו", "לנכרי", "אלא", "אם", "כן", "יודע", "בו", "שיכלה", "קודם", "הפסח"]) ∧
    (maySell true false p = false ∧ maySell true true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 20).take 6 = ["כל", "זמן", "שמותר", "לאוכלו", "מותר", "למוכרו"]) ∧
    (maySell false c true = true ∧ maySell false c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.SellingLeavenToAGentile
