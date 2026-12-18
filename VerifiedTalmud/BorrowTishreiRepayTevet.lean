import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 72b:15–16. Tishrei is the seventh month and Tevet the tenth. The question is put by Rav Yosef bar Ḥama or, in another version, by Rav Yose bar Abba. At first he held that one may not. He changed on hearing the ruling of Rabbi Elazar reported by Rabbi Shmuel bar Ḥiyya. -/
namespace Talmud.BorrowTishreiRepayTevet
open Catalog

def paragraph15 : List String := ["אמר", "רב", "ששת", "אמר", "רב", "הונא", "אין", "לוין", "על", "שער", "שבשוק", "אמר", "ליה", "רב", "יוסף", "בר", "חמא", "לרב", "ששת", "ואמרי", "לה", "רב", "יוסי", "בר", "אבא", "לרב", "ששת", "ומי", "א\"ר", "הונא", "הכי", "והא", "בעי", "מיני'", "מרב", "הונא", "הני", "בני", "בי", "רב", "דיזפי", "בתשרי", "ופרעי", "בטבת", "שרי", "או", "אסיר", "אמר", "להו", "הא", "חיטי", "בהיני", "והא", "חיטי", "בשילי", "אי", "בעי", "זבני", "ופרעי", "ליה"]
def paragraph16 : List String := ["מעיקרא", "סבר", "רב", "הונא", "אין", "לוין", "כיון", "דשמעה", "להא", "דא\"ר", "שמואל", "בר", "חייא", "א\"ר", "אלעזר", "לוין", "אמר", "איהו", "נמי", "לוין"]

def words : List String := paragraph15 ++ paragraph16
abbrev permitsBorrowing (firstView heardTradition : Bool) := firstView || heardTradition

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 0).take 3 = ["אמר", "רב", "ששת"]) else
  if p = «rav-huna» then decide ((words.drop 2).take 4 = ["ששת", "אמר", "רב", "הונא"]) else
  if p = «rav-yosef-b-chama» then decide ((words.drop 13).take 4 = ["רב", "יוסף", "בר", "חמא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-yose-b-abba» then decide ((paragraph15.drop 21).take 4 = ["רב", "יוסי", "בר", "אבא"]) else
  if p = «shmuel-bar-hiyya-bm72b» then decide ((paragraph16.drop 10).take 3 = ["שמואל", "בר", "חייא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((paragraph16.drop 14).take 1 = ["אלעזר"]) else
  false

theorem textualCase (tishrei tevet : Nat) :
    (participant «rav-yose-b-abba» = true ∧
     participant «shmuel-bar-hiyya-bm72b» = true ∧
     participant «rabbi-elazar-b-pedat» = true) ∧
    ((inPassage «rav-sheshet» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-yosef-b-chama» = true ∧
     (words.drop 40).take 4 = ["דיזפי", "בתשרי", "ופרעי", "בטבת"]) ∧
    (tishrei = 7 → tevet = 10 → tevet - tishrei = 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (h : Bool) :
    (participant «rav-yose-b-abba» = true ∧
     participant «shmuel-bar-hiyya-bm72b» = true ∧
     participant «rabbi-elazar-b-pedat» = true) ∧
    ((inPassage «rav-sheshet» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-yosef-b-chama» = true ∧
     (words.drop 76).take 4 = ["אמר", "איהו", "נמי", "לוין"]) ∧
    (permitsBorrowing false h = true ↔ h = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.BorrowTishreiRepayTevet
