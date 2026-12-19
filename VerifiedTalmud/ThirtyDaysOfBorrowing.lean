import VerifiedTalmud.Catalog
import VerifiedTalmud.RamiReadings
/-! 110b:1. The borrowed garment is the answer in Rami’s exchange, citing Rav Yehuda. Number days from one and test membership in the stated thirty-day period. Outside it this definition makes no further ruling. The local Chullin introduction equates the two names for the speaker citing the fringe exemption. Retain the separate father-in-law reading in Menachot. The contrast is textual. -/
namespace Talmud.ThirtyDaysOfBorrowing
open Catalog

def words : List String := ["טלית", "שאולה", "כל", "שלשים", "יום", "פטורה", "מן", "הציצית"]

def context110ap11 : List String := ["חזייה", "דלא", "הוה", "קא", "רמי", "חוטי", "אמר", "ליה", "מאי", "טעמא", "לית", "לך", "חוטי", "אמר", "ליה", "טלית", "שאולה", "היא", "ואמר", "רב", "יהודה"]
def context110ap6 : List String := ["בסורא", "לא", "אכלי", "כחלי", "בפומבדיתא", "אכלי", "כחלי", "רמי", "בר", "תמרי", "דהוא", "רמי", "בר", "דיקולי", "מפומבדיתא", "איקלע", "לסורא", "במעלי", "יומא", "דכפורי", "אפקינהו", "כולי", "עלמא", "לכחלינהו", "שדינהו", "אזל", "איהו", "נקטינהו", "אכלינהו"]
def statedWindow (day : Nat) := decide (1 ≤ day ∧ day ≤ 30)
def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context110ap11.drop 18).take 3 = ["ואמר", "רב", "יהודה"]) else
  if p = «rami-b-tamrei» then decide ((context110ap6.drop 7).take 3 = ["רמי", "בר", "תמרי"]) else
  if p = «rami-bar-dikkulei» then decide ((context110ap6.drop 11).take 3 = ["רמי", "בר", "דיקולי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rami-b-tamrei» = true ∧
     (words.drop 0).take 5 = ["טלית", "שאולה", "כל", "שלשים", "יום"]) ∧
    (((context110ap11.drop 15).take 3 = ["טלית", "שאולה", "היא"]) ∧ (statedWindow 30 = true ∧ (statedWindow (n+1) = true ↔ n < 30))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [statedWindow] <;> omega

theorem consequence  :
    (inPassage «rami-b-tamrei» = true ∧
     inPassage «rami-bar-dikkulei» = true ∧
     (words.drop 5).take 3 = ["פטורה", "מן", "הציצית"]) ∧
    (((context110ap11.drop 15).take 3 = ["טלית", "שאולה", "היא"]) ∧ (RamiReadings.parse RamiReadings.localText = some .alias ∧ RamiReadings.parse RamiReadings.parallelText = some .inLaw)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  exact RamiReadings.labels

end Talmud.ThirtyDaysOfBorrowing
