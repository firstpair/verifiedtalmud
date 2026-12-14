import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 74a:6–8. The Mishnah speaks of courtyards in the plural. The objector appears only under an abbreviation and is not named here. Shmuel permitted an alley for which a side post was made; the Gemara brings it for an alley with one courtyard, so the wording was not treated as binding. -/
namespace Talmud.AlleyOfIvutBarIhi
open Catalog

def paragraph6 : List String := ["יתיב", "רב", "ברונא", "וקאמר", "להא", "שמעתא", "א\"ל", "ר\"א", "בר", "בי", "רב", "אמר", "שמואל", "הכי", "א\"ל", "אין", "א\"ל", "אחוי", "לי", "אושפיזיה", "אחוי", "ליה", "אתא", "לקמיה", "דשמואל", "אמר", "ליה", "אמר", "מר", "הכי", "אמר", "ליה", "אין"]
def paragraph7 : List String := ["והא", "מר", "הוא", "דאמר", "אין", "לנו", "בעירובין", "אלא", "כלשון", "משנתינו", "שהמבוי", "לחצירות", "כחצר", "לבתים", "אישתיק"]
def paragraph8 : List String := ["קבלה", "מיניה", "או", "לא", "קבלה", "מיניה", "ת\"ש", "דההוא", "מבואה", "דהוה", "דייר", "ביה", "איבות", "בר", "איהי", "עבד", "ליה", "לחייא", "ושרא", "ליה", "שמואל"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev alleyPermitted (courtyards : Nat) (wordingBinds : Bool) := decide (2 ≤ courtyards) || !wordingBinds

def inPassage (p : Person) : Bool :=
  if p = «rav-berona» then decide ((words.drop 1).take 2 = ["רב", "ברונא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 12).take 1 = ["שמואל"]) else
  if p = «ivut-b-ihi» then decide ((words.drop 60).take 3 = ["איבות", "בר", "איהי"]) else
  false

theorem textualCase  :
    (inPassage «rav-berona» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «ivut-b-ihi» = true ∧
     (words.drop 43).take 4 = ["שהמבוי", "לחצירות", "כחצר", "לבתים"]) ∧
    (alleyPermitted 2 true = true ∧ alleyPermitted 1 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-berona» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «ivut-b-ihi» = true ∧
     (words.drop 63).take 6 = ["עבד", "ליה", "לחייא", "ושרא", "ליה", "שמואל"]) ∧
    (alleyPermitted 1 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AlleyOfIvutBarIhi
