import VerifiedTalmud.Catalog
/-! 120a:2–3. The first flag says the offering is of the most sacred order, the second that it was slaughtered in the south. Such an offering remains subject to misuse. The first flag selects Rabba’s view, the second says the offering descended. Rabba says it shall not ascend; Rav Yosef says it shall. -/
namespace Talmud.MostHolyOfferingsThatDescended
open Catalog

def paragraph2 : List String := ["לאו", "היינו", "פלוגתא", "דרבה", "ורב", "יוסף", "דתנן", "קדשי", "קדשים", "ששחטן", "בדרום", "מועלין", "בהן", "(ואם", "עלו", "לא", "ירדו)"]
def paragraph3 : List String := ["ואיבעיא", "להו", "ירדו", "מהו", "שיעלו", "רבה", "אמר", "לא", "יעלו", "ורב", "יוסף", "אמר", "יעלו"]

def words : List String := paragraph2 ++ paragraph3
abbrev misuseApplies (mostHoly slaughteredSouth : Bool) := mostHoly && slaughteredSouth
abbrev ascendsAgain (rabbahView descended : Bool) := !(rabbahView && descended)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 22).take 4 = ["רבה", "אמר", "לא", "יעלו"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 26).take 4 = ["ורב", "יוסף", "אמר", "יעלו"]) else
  false

theorem textualCase (m s : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 7).take 6 = ["קדשי", "קדשים", "ששחטן", "בדרום", "מועלין", "בהן"]) ∧
    (misuseApplies m s = true ↔ m = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

theorem consequence (r d : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 22).take 8 = ["רבה", "אמר", "לא", "יעלו", "ורב", "יוסף", "אמר", "יעלו"]) ∧
    (ascendsAgain r d = false ↔ r = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases d <;> decide

end Talmud.MostHolyOfferingsThatDescended
