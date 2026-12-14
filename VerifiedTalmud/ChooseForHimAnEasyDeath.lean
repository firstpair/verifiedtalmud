import VerifiedTalmud.Catalog
/-! 52b:19–20. The flags mark the sword and the neck. Rav Naḥman in Rabba bar Avuh’s name: love your neighbour as yourself, so choose an easy death for him. -/
namespace Talmud.ChooseForHimAnEasyDeath
open Catalog

def paragraph19 : List String := ["נפקא", "ליה", "מדתניא", "(דברים", "כא,", "ט)", "ואתה", "תבער", "הדם", "הנקי", "מקרבך", "הוקשו", "כל", "שופכי", "דמים", "לעגלה", "ערופה", "מה", "להלן", "בסייף", "ומן", "הצואר", "אף", "כאן", "בסייף", "ומן", "הצואר"]
def paragraph20 : List String := ["אי", "מה", "להלן", "בקופיץ", "וממול", "עורף", "אף", "כאן", "בקופיץ", "וממול", "עורף", "אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "אמר", "קרא", "ואהבת", "לרעך", "כמוך", "ברור", "לו", "מיתה", "יפה:"]

def words : List String := paragraph19 ++ paragraph20
abbrev bySwordAtNeck (sword neck : Bool) := sword && neck
abbrev easyDeath (atNape cleaver : Bool) := !atNape && !cleaver

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 38).take 5 = ["אמר", "רב", "נחמן", "אמר", "רבה"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 42).take 4 = ["רבה", "בר", "אבוה", "אמר"]) else
  false

theorem textualCase (s n : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 17).take 5 = ["מה", "להלן", "בסייף", "ומן", "הצואר"]) ∧
    (bySwordAtNeck s n = true ↔ (s = true ∧ n = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases n <;> decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 50).take 4 = ["ברור", "לו", "מיתה", "יפה:"]) ∧
    (easyDeath false false = true ∧ easyDeath true false = false ∧ easyDeath false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ChooseForHimAnEasyDeath
