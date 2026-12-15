import VerifiedTalmud.Catalog
/-! 83a:8–10. The flag marks one of the four occasions in the year; the number is the dinars the buyer paid. On those occasions the butcher is compelled even for one dinar; on other days not. The first flag marks the groom’s household, the second the larger feast. It teaches in passing that the custom is to prepare more at the groom’s house. Plain Rabbi Yehuda of the Mishnah is Rabbi Yehuda bar Ilai. -/
namespace Talmud.ThousandDinarOxForOneDinar
open Catalog

def paragraph8 : List String := ["בארבעה", "פרקים", "אלו", "משחיטין", "את", "הטבח", "בעל", "כרחו", "אפילו", "שור", "שוה", "אלף", "דינרים", "ואין", "לו", "ללוקח", "אלא", "דינר", "כופין", "אותו", "לשחוט", "לפיכך", "אם", "מת", "מת", "ללוקח", "אבל", "בשאר", "ימות", "השנה", "אינו", "כן", "לפיכך", "אם", "מת", "מת", "למוכר:"]
def paragraph9 : List String := ["גמ׳", "תנא", "אם", "לא", "הודיעו", "הולך", "ושוחט", "ואינו", "נמנע:"]
def paragraph10 : List String := ["אמר", "רבי", "יהודה", "אימתי", "[וכו']:", "למה", "לי", "למיתני", "את", "האם", "לחתן", "ואת", "הבת", "לכלה", "מלתא", "אגב", "אורחיה", "קמשמע", "לן", "דאורח", "ארעא", "למטרח", "בי", "חתנא", "טפי", "מבי", "כלתא:"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev mustSlaughter (festivalEve : Bool) (paid : Nat) : Bool := festivalEve && decide (1 ≤ paid)
abbrev getsMother (groomSide biggerFeast : Bool) : Bool := groomSide && biggerFeast

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 46).take 3 = ["אמר", "רבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 10 = ["אפילו", "שור", "שוה", "אלף", "דינרים", "ואין", "לו", "ללוקח", "אלא", "דינר"]) ∧
    (mustSlaughter true 1 = true ∧ mustSlaughter false 1000 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 67).take 5 = ["למטרח", "בי", "חתנא", "טפי", "מבי"]) ∧
    (getsMother true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ThousandDinarOxForOneDinar
