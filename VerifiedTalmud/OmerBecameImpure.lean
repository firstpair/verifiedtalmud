import VerifiedTalmud.Catalog
/-! 72a:9–10. The flag records whether another measure is at hand. He holds that an omer not reaped as commanded is invalid, so a replacement reaped by day would not serve. -/
namespace Talmud.OmerBecameImpure
open Catalog

def paragraph9 : List String := ["אמר", "רבה", "לא", "קשיא", "הא", "רבי", "והא", "ר'", "אלעזר", "בר'", "שמעון", "דתניא", "היה", "עומד", "ומקריב", "מנחת", "העומר", "ונטמאת", "אם", "יש", "אחרת", "אומר", "לו", "הבא", "אחרת", "תחתיה", "ואם", "לאו", "אומר", "לו", "הוי", "פקח", "ושתוק", "דברי", "רבי"]
def paragraph10 : List String := ["ר'", "אלעזר", "בר'", "שמעון", "אומר", "בין", "כך", "ובין", "כך", "אומר", "לו", "הוי", "פקח", "ושתוק", "שכל", "העומר", "שנקצר", "שלא", "כמצותו", "פסול"]

def words : List String := paragraph9 ++ paragraph10
def replaces (p : Person) (otherAvailable : Bool) : Bool := decide (p = «rabi») && otherAvailable

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 2 = ["אמר", "רבה"]) else
  if p = «rabi» then decide ((words.drop 33).take 2 = ["דברי", "רבי"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 8).take 1 = ["אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 18).take 8 = ["אם", "יש", "אחרת", "אומר", "לו", "הבא", "אחרת", "תחתיה"]) ∧
    (replaces «rabi» true = true ∧ replaces «rabi» false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 49).take 6 = ["שכל", "העומר", "שנקצר", "שלא", "כמצותו", "פסול"]) ∧
    (∀ b : Bool, replaces «rabbi-elazar-b-shimon» b = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OmerBecameImpure
