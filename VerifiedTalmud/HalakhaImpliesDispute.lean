import VerifiedTalmud.Catalog
/-! 113a:1. The first flag marks a ruling phrased as halakha, the second a view no one disputes. Rav Yosef answers that the difference does not matter, and Abaye replies that one learns the tradition like a song. Rabbi Eliezer ben Ya’akov is not linked because the catalog has two indistinguishable entries for him. Link 0 is Rav Yosef, link 1 Rav Yehuda and link 2 Shmuel. -/
namespace Talmud.HalakhaImpliesDispute
open Catalog

def words : List String := ["חדא", "מינייהו", "בטולי", "מבטיל", "קמ\"ל", "אמר", "רב", "יוסף", "אמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כרבי", "אליעזר", "בן", "יעקב", "א\"ל", "אביי", "הלכה", "מכלל", "דפליגי", "אמר", "ליה", "מאי", "נפקא", "לך", "מינה", "אמר", "ליה", "גמרא", "גמור", "זמורתא", "תהא:"]

abbrev impliesDispute (saidHalakha unanimous : Bool) := saidHalakha && !unanimous
def chainLink (n : Nat) : Person := if n = 0 then «rav-yosef-b-chiyya» else if n = 1 then «rav-yehudah-b-yechezkel» else «shmuel-(amora)»

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 5).take 4 = ["אמר", "רב", "יוסף", "אמר"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 9).take 4 = ["רב", "יהודה", "אמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 11).take 3 = ["אמר", "שמואל", "הלכה"]) else
  if p = «abaye» then decide ((words.drop 19).take 3 = ["אביי", "הלכה", "מכלל"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 20).take 3 = ["הלכה", "מכלל", "דפליגי"]) ∧
    (impliesDispute true false = true ∧ impliesDispute true true = false ∧ impliesDispute false u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 5).take 8 = ["אמר", "רב", "יוסף", "אמר", "רב", "יהודה", "אמר", "שמואל"]) ∧
    (chainLink 0 = «rav-yosef-b-chiyya» ∧ chainLink 1 = «rav-yehudah-b-yechezkel» ∧ chainLink 2 = «shmuel-(amora)») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HalakhaImpliesDispute
