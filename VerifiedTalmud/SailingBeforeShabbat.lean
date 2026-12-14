import VerifiedTalmud.Catalog
/-! 19a:8–9. The first flag marks departure at least three days before Shabbat. The second marks a voyage for a commandment. Here the second flag marks a siege that has already begun, in line with Shammai’s reading of the verse. -/
namespace Talmud.SailingBeforeShabbat
open Catalog

def paragraph8 : List String := ["ת\"ר", "אין", "מפליגין", "בספינה", "פחות", "מג'", "ימים", "קודם", "לשבת", "במה", "דברים", "אמורים", "לדבר", "הרשות", "אבל", "לדבר", "מצוה", "שפיר", "דמי", "ופוסק", "עמו", "על", "מנת", "לשבות", "ואינו", "שובת", "דברי", "רבי", "רשב\"ג", "אומר", "אינו", "צריך", "ומצור", "לצידן", "אפילו", "בע\"ש", "מותר:"]
def paragraph9 : List String := ["ת\"ר", "אין", "צרין", "על", "עיירות", "של", "נכרים", "פחות", "מג'", "ימים", "קודם", "לשבת", "ואם", "התחילו", "אין", "מפסיקין", "וכן", "היה", "שמאי", "אומר", "(דברים", "כ,", "כ)", "עד", "רדתה", "אפי'", "בשבת:"]

def words : List String := paragraph8 ++ paragraph9
abbrev allowed (early special : Bool) := early || special

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 26).take 2 = ["דברי", "רבי"]) else
  if p = «shammai» then decide ((words.drop 55).take 1 = ["שמאי"]) else
  false

theorem textualCase (e m : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «shammai» = true ∧
     (words.drop 12).take 7 = ["לדבר", "הרשות", "אבל", "לדבר", "מצוה", "שפיר", "דמי"]) ∧
    (allowed e m = false ↔ e = false ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases m <;> decide

theorem consequence (e b : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «shammai» = true ∧
     (words.drop 49).take 4 = ["ואם", "התחילו", "אין", "מפסיקין"]) ∧
    (allowed e b = false ↔ e = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases b <;> decide

end Talmud.SailingBeforeShabbat
