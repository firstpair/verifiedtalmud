import VerifiedTalmud.Catalog
/-! 12a:9–10. The flags record rubbing and killing. Abba Shaul’s stricter view, which forbids rubbing, is not modeled. The first flag marks one who follows Beit Hillel, who permit; the second marks Shabbat. Only Beit Shammai forbid, and only on Shabbat. The tanna reporting the dispute is abbreviated and not named here. -/
namespace Talmud.RubAndDiscard
open Catalog

def paragraph9 : List String := ["ת\"ר", "אין", "פולין", "ברה\"ר", "מפני", "הכבוד", "כיוצא", "בו", "אמר", "(רב)", "יהודה", "ואמרי", "לה", "רבי", "נחמיה", "אין", "עושין", "אפיקטויזין", "ברה\"ר", "מפני", "הכבוד", "ת\"ר", "המפלה", "את", "כליו", "מולל", "וזורק", "ובלבד", "שלא", "יהרוג", "אבא", "שאול", "אומר", "נוטל", "וזורק", "ובלבד", "שלא", "ימלול", "אמר", "רב", "הונא", "הלכה", "מולל", "וזורק", "וזהו", "כבודו", "ואפי'", "בחול", "רבה", "מקטע", "להו", "ורב", "ששת", "מקטע", "להו", "רבא", "שדי", "להו", "לקנא", "דמיא", "אמר", "להו", "רב", "נחמן", "לבנתיה", "קטולין", "ואשמעינן", "לי", "קלא", "דסנוותי"]
def paragraph10 : List String := ["תניא", "רשב\"א", "אומר", "אין", "הורגין", "את", "המאכולת", "בשבת", "דברי", "ב\"ש", "וב\"ה", "מתירין"]

def words : List String := paragraph9 ++ paragraph10
abbrev allowed (rubs kills : Bool) := rubs && !kills
abbrev mayKill (followsHillel onShabbat : Bool) := followsHillel || !onShabbat

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 39).take 3 = ["רב", "הונא", "הלכה"]) else
  if p = «abba-shaul» then decide ((words.drop 30).take 3 = ["אבא", "שאול", "אומר"]) else
  false

theorem textualCase (r k : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «abba-shaul» = true ∧
     (words.drop 25).take 5 = ["מולל", "וזורק", "ובלבד", "שלא", "יהרוג"]) ∧
    (allowed r k = true ↔ r = true ∧ k = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases k <;> decide

theorem consequence (h s : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «abba-shaul» = true ∧
     (words.drop 73).take 5 = ["אין", "הורגין", "את", "המאכולת", "בשבת"]) ∧
    (mayKill h s = false ↔ h = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> decide

end Talmud.RubAndDiscard
