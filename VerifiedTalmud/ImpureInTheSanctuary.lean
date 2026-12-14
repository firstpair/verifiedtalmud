import VerifiedTalmud.Catalog
/-! 95b:14–17. The first flag marks a time when those impure from a corpse are sent out, the second a zav who entered. When the corpse-impure are not sent out, neither are zavim and lepers. The verse applies even to part of the camp, so permission for the courtyard does not release the Sanctuary. The second version in his name reaches the opposite result. -/
namespace Talmud.ImpureInTheSanctuary
open Catalog

def paragraph14 : List String := ["רבי", "אליעזר", "אומר", "יכול", "דחקו", "זבין", "ונכנסו", "לעזרה", "בפסח", "הבא", "בטומאה", "יכול", "יהו", "חייבין", "תלמוד", "לומר", "(במדבר", "ה,", "ב)", "וישלחו", "מן", "המחנה", "כל", "צרוע", "וכל", "זב", "וכל", "טמא", "לנפש", "בזמן", "שטמאי", "מתים", "משתלחין", "זבין", "ומצורעין", "משתלחין", "אין", "טמאי", "מתים", "משתלחין", "אין", "זבין", "ומצורעין", "משתלחין"]
def paragraph15 : List String := ["בעי", "רב", "יוסף", "דחקו", "טמאי", "מתים", "ונכנסו", "להיכל", "בפסח", "הבא", "בטומאה", "מהו", "מדאישתרי", "טומאת", "עזרה", "אישתרי", "נמי", "טומאת", "היכל", "או", "דילמא", "מאי", "דאישתרי", "אישתרי", "מאי", "דלא", "אישתרי", "לא", "אישתרי"]
def paragraph16 : List String := ["אמר", "רבא", "אמר", "קרא", "(במדבר", "ה,", "ב)", "וישלחו", "מן", "המחנה", "אפילו", "מקצת", "מחנה"]
def paragraph17 : List String := ["איכא", "דאמרי", "אמר", "רבא", "אמר", "קרא", "וישלחו", "מן", "המחנה", "אל", "מחוץ", "למחנה", "תשלחום", "כל", "היכא", "דקרינן", "ביה", "אל", "מחוץ", "למחנה", "תשלחום", "קרינן", "ביה", "וישלחו", "מן", "המחנה"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
abbrev zavLiable (corpseImpureSentOut zavEntered : Bool) := corpseImpureSentOut && zavEntered
abbrev sentOut (fromWholeCamp fromPartOfCamp : Bool) := fromWholeCamp || fromPartOfCamp

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 0).take 5 = ["רבי", "אליעזר", "אומר", "יכול", "דחקו"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 44).take 8 = ["בעי", "רב", "יוסף", "דחקו", "טמאי", "מתים", "ונכנסו", "להיכל"]) else
  if p = «rava» then decide ((words.drop 73).take 4 = ["אמר", "רבא", "אמר", "קרא"]) else
  false

theorem textualCase (z : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 36).take 8 = ["אין", "טמאי", "מתים", "משתלחין", "אין", "זבין", "ומצורעין", "משתלחין"]) ∧
    (zavLiable false z = false ∧ zavLiable true true = true) := by
  refine ⟨by decide, ?_⟩
  cases z <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 80).take 6 = ["וישלחו", "מן", "המחנה", "אפילו", "מקצת", "מחנה"]) ∧
    (sentOut false true = true ∧ sentOut w true = true ∧ sentOut false false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ImpureInTheSanctuary
