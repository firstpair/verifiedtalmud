import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 96a:14. Follow the resolution of Rav Zevid bar Rav Oshaya’s objection. Within the two acts compared here, model the stronger act as effective regardless of order, maamar only when first. Distinguish Rav Taḥlifa bar Avimi’s statement about maamar from Rav Yehuda’s report in Shmuel’s name about a divorce document. Rabbi Meir mentions both. Maamar can work initially without meeting the unconditional test. -/
namespace Talmud.AnOmissionFromTheListOfActs
open Catalog

def words : List String := ["ביאה", "דפסלה", "בין", "בתחלה", "בין", "בסוף", "פסיקא", "ליה", "מאמר", "דבתחילה", "פסיל", "בסוף", "לא", "פסיל", "לא", "פסיקא", "ליה"]
def context96ap10 : List String := ["בן", "תשע", "שנים", "וכו':", "בן", "תשע", "שנים", "ויום", "אחד", "תחלה", "פסיל", "בסוף", "לא", "פסיל", "והתני", "רב", "זביד", "ב\"ר", "אושעיא", "העושה", "מאמר", "ביבמתו", "ואח\"כ", "בא", "אחיו", "שהוא", "בן", "ט'", "שנים", "ויום", "אחד", "עליה", "פסלה"]
def context96ap15 : List String := ["איתמר", "נמי", "אמר", "רב", "יהודה", "אמר", "שמואל", "יש", "לו", "גט", "וכן", "אמר", "רב", "תחליפא", "בר", "אבימי", "יש", "לו", "מאמר", "תניא", "נמי", "הכי", "יש", "לו", "גט", "ויש", "לו", "מאמר", "דברי", "ר\"מ"]


def prevents (fullAct first : Bool) := fullAct || first
def alwaysPrevents (fullAct : Bool) := prevents fullAct true && prevents fullAct false

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid-b-oshaya» then decide ((context96ap10.drop 15).take 4 = ["רב", "זביד", "ב\"ר", "אושעיא"]) else
  if p = «rav-tahlifa-bar-avimi» then decide ((context96ap15.drop 12).take 4 = ["רב", "תחליפא", "בר", "אבימי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((context96ap15.drop 2).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((context96ap15.drop 5).take 2 = ["אמר", "שמואל"]) else
  if p = «rabbi-meir» then decide ((context96ap15.drop 28).take 2 = ["דברי", "ר\"מ"]) else
  false

theorem bothPositions (a : Bool) :
    (inPassage «rav-zevid-b-oshaya» = true ∧
     (words.drop 0).take 8 = ["ביאה", "דפסלה", "בין", "בתחלה", "בין", "בסוף", "פסיקא", "ליה"]) ∧
    (alwaysPrevents a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem effectiveButUnlisted (first : Bool) :
    (inPassage «rav-tahlifa-bar-avimi» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 8).take 9 = ["מאמר", "דבתחילה", "פסיל", "בסוף", "לא", "פסיל", "לא", "פסיקא", "ליה"]) ∧
    (prevents false first ≠ alwaysPrevents false ↔ first = true) := by
  refine ⟨by decide, ?_⟩
  cases first <;> decide

end Talmud.AnOmissionFromTheListOfActs
