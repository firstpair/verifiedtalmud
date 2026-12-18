import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 9b:3–5. From “to every man grass in the field”: rain falls for one man, one field, even one plant; the flags mark need and merit. Rain fell only on the beds he said needed water. He is the catalog’s Rav Daniel bar Rav Ketina. -/
namespace Talmud.RainForOneGardenBed
open Catalog

def paragraph3 : List String := ["ואף", "ר\"ל", "סבר", "מטר", "בשביל", "יחיד", "דאמר", "ר\"ל", "מנין", "למטר", "בשביל", "יחיד", "דכתיב", "(זכריה", "י,", "א)", "שאלו", "מה'", "מטר", "בעת", "מלקוש", "ה'", "עושה", "חזיזים", "ומטר", "גשם", "יתן", "להם", "לאיש", "עשב", "בשדה"]
def paragraph4 : List String := ["יכול", "לכל", "תלמוד", "לומר", "לאיש", "ותניא", "אי", "לאיש", "יכול", "לכל", "שדותיו", "ת\"ל", "שדה", "אי", "שדה", "יכול", "לכל", "השדה", "ת\"ל", "עשב"]
def paragraph5 : List String := ["כי", "הא", "דרב", "דניאל", "בר", "קטינא", "הוה", "ליה", "ההיא", "גינתא", "כל", "יומא", "הוה", "אזיל", "וסייר", "לה", "אמר", "הא", "מישרא", "בעיא", "מיא", "והא", "מישרא", "לא", "בעיא", "מיא", "ואתא", "מיטרא", "וקמשקי", "כל", "היכא", "דמיבעי", "ליה", "מיא"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev rains (needsWater merit : Bool) : Bool := needsWater && merit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 6).take 2 = ["דאמר", "ר\"ל"]) else
  if p = «rebbi-daniel-b-rav-qatina» then decide ((words.drop 53).take 4 = ["דרב", "דניאל", "בר", "קטינא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «zechariah» then decide ((paragraph3.drop 13).take 3 = ["(זכריה", "י,", "א)"]) else
  false

theorem textualCase (n : Bool) :
    (participant «zechariah» = true) ∧
    ((inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rebbi-daniel-b-rav-qatina» = true ∧
     (words.drop 8).take 4 = ["מנין", "למטר", "בשביל", "יחיד"]) ∧
    (rains true true = true ∧ rains n false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (m : Bool) :
    (participant «zechariah» = true) ∧
    ((inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rebbi-daniel-b-rav-qatina» = true ∧
     (words.drop 72).take 5 = ["והא", "מישרא", "לא", "בעיא", "מיא"]) ∧
    (rains false m = false ∧ rains true m = m)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.RainForOneGardenBed
