import VerifiedTalmud.Catalog
/-! 56b:9–10. The first flag selects Rabbi’s view and the second records that the crop was removed, not merely pierced. Apply Rabbi’s view to a removed organ. Rabbi Tzadok, the companion of Rabbi Simai, has namesakes and is not linked. -/
namespace Talmud.CropRemovedInBirds
open Catalog

def paragraph9 : List String := ["מתני׳", "ואלו", "כשרות", "בעוף", "ניקבה", "הגרגרת", "או", "שנסדקה", "הכתה", "חולדה", "על", "ראשה", "מקום", "שאינו", "עושה", "אותה", "טרפה", "ניקב", "הזפק", "רבי", "אומר", "אפילו", "ניטל", "יצאו", "בני", "מעיה", "ולא", "ניקבו", "נשתברו", "גפיה", "נשתברו", "רגליה", "נמרטו", "כנפיה", "רבי", "יהודה", "אומר", "אם", "נטלה", "הנוצה", "פסולה:"]
def paragraph10 : List String := ["גמ׳", "תנו", "רבנן", "מעשה", "ברבי", "סימאי", "ורבי", "צדוק", "שהלכו", "לעבר", "שנה", "בלוד", "ושבתו", "באונו", "והורו", "בטרפחת", "כרבי", "בזפק"]

def words : List String := paragraph9 ++ paragraph10
abbrev valid (rabbiView removed : Bool) := rabbiView || !removed

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 19).take 3 = ["רבי", "אומר", "אפילו"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 34).take 3 = ["רבי", "יהודה", "אומר"]) else
  if p = «rebbi-simai» then decide ((words.drop 46).take 1 = ["סימאי"]) else
  false

theorem textualCase (v r : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rebbi-simai» = true ∧
     (words.drop 17).take 6 = ["ניקב", "הזפק", "רבי", "אומר", "אפילו", "ניטל"]) ∧
    (valid v r = true ↔ v = true ∨ r = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rebbi-simai» = true ∧
     (words.drop 55).take 4 = ["והורו", "בטרפחת", "כרבי", "בזפק"]) ∧
    (valid true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.CropRemovedInBirds
