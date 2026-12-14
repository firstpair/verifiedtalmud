import VerifiedTalmud.Catalog
/-! 27a:6–8. Strict marks prohibition in a mixed-cause case. Earlier records that the pot already received the cooking effect before permitted wood was introduced. Compare the strict and permissive positions, holding the timing fixed in the alternative version. -/
namespace Talmud.AbayePotTiming
open Catalog

def paragraph6 : List String := ["אמר", "אביי", "אם", "תמצא", "לומר", "זה", "וזה", "גורם", "אסור", "רבי", "היינו", "ר'", "אליעזר", "ואם", "תמצי", "לומר", "זה", "וזה", "גורם", "מותר", "והכא", "משום", "דיש", "שבח", "עצים", "בפת", "הוא", "הני", "קערות", "וכוסות", "וצלוחיות", "אסירי"]
def paragraph7 : List String := ["כי", "פליגי", "בתנור", "וקדירה", "למ\"ד", "זה", "וזה", "גורם", "אסור", "אסור", "למאן", "דאמר", "זה", "וזה", "גורם", "מותר", "שרי"]
def paragraph8 : List String := ["איכא", "דאמרי", "אפי'", "למ\"ד", "זה", "וזה", "גורם", "מותר", "קדירה", "אסורה", "דהא", "קבלה", "בישולא", "מקמי", "דניתן", "עצים", "דהיתירא"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev barred (strict earlier : Bool) := strict || earlier

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rabi» then decide ((words.drop 9).take 1 = ["רבי"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 12).take 1 = ["אליעזר"]) else
  false

theorem textualCase (strict earlier : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 32).take 4 = ["כי", "פליגי", "בתנור", "וקדירה"] ∧
     (words.drop 57).take 5 = ["קדירה", "אסורה", "דהא", "קבלה", "בישולא"]) ∧
    (barred strict earlier ≠ strict ↔ strict = false ∧ earlier = true) := by
  refine ⟨by decide, ?_⟩
  cases strict <;> cases earlier <;> decide

theorem consequence (earlier : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 62).take 4 = ["מקמי", "דניתן", "עצים", "דהיתירא"]) ∧
    (barred true earlier = barred false earlier ↔ earlier = true) := by
  refine ⟨by decide, ?_⟩
  cases earlier <;> decide

end Talmud.AbayePotTiming
