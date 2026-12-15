import VerifiedTalmud.Catalog
/-! 32a:10–11. Rabbi Meir spoke there only of vessels fit to receive something; the case here is not. The first flag is fitness to receive; the second that Rabbi Meir's view is followed. Unfinished Ḥaraniyyot pots are pure in the tent of a corpse and impure when carried by a zav. Rav Yosef ascribes it to Rabbi Eliezer son of Rabbi Tzadok, who is left unnamed: the catalog's entries for that name cannot yet be told apart. The first flag is carrying by a zav; the second the tent of a corpse. -/
namespace Talmud.VesselsFitToReceiveAndUnfinishedPots
open Catalog

def paragraph10 : List String := ["א\"ל", "אביי", "ממאי", "דלמא", "עד", "כאן", "לא", "קאמר", "ר'", "מאיר", "התם", "אלא", "דחזי", "לקבולי", "ביה", "מידי", "אבל", "הכא", "למאי", "חזי", "לקבולי", "ביה", "פשיטי"]
def paragraph11 : List String := ["איכא", "דאמרי", "אמר", "רב", "יוסף", "ר'", "אליעזר", "בר'", "צדוק", "היא", "דתנן", "אלפסין", "חרניות", "טהורות", "באהל", "המת", "וטמאות", "במשא", "הזב"]

def words : List String := paragraph10 ++ paragraph11
abbrev susceptible (fitToReceive meir : Bool) : Bool := fitToReceive && meir
abbrev potImpure (zavCarry tent : Bool) : Bool := zavCarry && !tent

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rabbi-meir» then decide ((words.drop 9).take 1 = ["מאיר"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 26).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 11).take 5 = ["אלא", "דחזי", "לקבולי", "ביה", "מידי"]) ∧
    (susceptible true true = true ∧ susceptible false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (z : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 36).take 6 = ["טהורות", "באהל", "המת", "וטמאות", "במשא", "הזב"]) ∧
    (potImpure true false = true ∧ potImpure z true = false) := by
  refine ⟨by decide, ?_⟩
  cases z <;> decide

end Talmud.VesselsFitToReceiveAndUnfinishedPots
