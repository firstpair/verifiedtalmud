import VerifiedTalmud.Catalog
/-! 51b:3–4. The flag records that the pit was already deep enough to kill before he added to it. Rav Zevid assigns both teachings to Rabbi. The first digger is exempt only when his pit could neither kill nor injure. -/
namespace Talmud.LastDiggerLiable
open Catalog

def paragraph3 : List String := ["והא", "סייד", "וכייד", "דקא", "עבד", "קמא", "שיעור", "מיתה", "וקתני", "אחרון", "חייב", "אמרי", "התם", "שלא", "היה", "בו", "הבל", "למיתה", "ובא", "אחר", "והוסיף", "בה", "הבל", "למיתה"]
def paragraph4 : List String := ["איכא", "דאמרי", "אמר", "רב", "זביד", "הא", "והא", "רבי", "הך", "דקתני", "כולן", "חייבין", "שפיר", "הא", "דקתני", "אחרון", "חייב", "כגון", "שלא", "היה", "בו", "הבל", "לא", "למיתה", "ולא", "לנזקין", "ובא", "אחר", "והוסיף", "בו", "הבל", "בין", "למיתה", "בין", "לנזקין"]

def words : List String := paragraph3 ++ paragraph4
abbrev lastAlone (firstLethal : Bool) := !firstLethal
abbrev firstShares (firstHarmful : Bool) := firstHarmful

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 28).take 1 = ["זביד"]) else
  if p = «rabi» then decide ((words.drop 30).take 2 = ["והא", "רבי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 13).take 11 = ["שלא", "היה", "בו", "הבל", "למיתה", "ובא", "אחר", "והוסיף", "בה", "הבל", "למיתה"]) ∧
    (lastAlone f = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 41).take 9 = ["כגון", "שלא", "היה", "בו", "הבל", "לא", "למיתה", "ולא", "לנזקין"]) ∧
    (firstShares h = false ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.LastDiggerLiable
