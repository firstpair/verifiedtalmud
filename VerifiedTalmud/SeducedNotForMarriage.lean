import VerifiedTalmud.Catalog
/-! 46a:3–4. Rav warns them that the proof can be turned around. The baraita may speak of seduction that was not for the sake of marriage. The flags record her consent and her father’s. Betrothal needs the father’s consent as well. -/
namespace Talmud.SeducedNotForMarriage
open Catalog

def paragraph3 : List String := ["אמר", "להו", "רב", "לא", "תיזלו", "בתר", "איפכא", "יכול", "לשנויי", "לכו", "כגון", "שפיתה", "שלא", "לשום", "אישות", "פיתה", "שלא", "לשום", "אישות", "קרא", "בעי", "אמר", "ר\"נ", "בר", "יצחק", "לומר", "שמשלם", "קנס", "כמפותה"]
def paragraph4 : List String := ["א\"ל", "רב", "יוסף", "אי", "הכי", "היינו", "דתנינא", "(שמות", "כב,", "טו)", "מהר", "ימהרנה", "לו", "לאשה", "שצריכה", "הימנו", "קידושין", "ואם", "פיתה", "לשום", "אישות", "קידושין", "למה", "לי", "א\"ל", "אביי", "צריכה", "קידושין", "לדעת", "אביה"]

def words : List String := paragraph3 ++ paragraph4
abbrev baraitaCase (seduced forMarriage : Bool) := seduced && !forMarriage
abbrev betrothed (herConsent fatherConsent : Bool) := herConsent && fatherConsent

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["אמר", "להו", "רב"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 22).take 3 = ["ר\"נ", "בר", "יצחק"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 30).take 2 = ["רב", "יוסף"]) else
  if p = «abaye» then decide ((words.drop 54).take 1 = ["אביי"]) else
  false

theorem textualCase (s m : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 10).take 5 = ["כגון", "שפיתה", "שלא", "לשום", "אישות"]) ∧
    (baraitaCase s m = true ↔ s = true ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases m <;> decide

theorem consequence (h f : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 55).take 4 = ["צריכה", "קידושין", "לדעת", "אביה"]) ∧
    (betrothed h f = true ↔ h = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases f <;> decide

end Talmud.SeducedNotForMarriage
