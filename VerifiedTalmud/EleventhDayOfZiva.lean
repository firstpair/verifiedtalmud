import VerifiedTalmud.Catalog
/-! 72a:5–6. The first flag takes the view of the House of Shammai; the second says the sighting was on the eleventh day itself. Within the eleven days both Houses agree they are liable. On the eleventh day the House of Shammai holds them liable and the House of Hillel exempts them. -/
namespace Talmud.EleventhDayOfZiva
open Catalog

def paragraph5 : List String := ["גמ׳", "ת\"ר", "ושוין", "בטובלת", "לילה", "לזבה", "שאינה", "טבילה", "ושוין", "ברואה", "בתוך", "י\"א", "יום", "וטבלה", "לערב", "ושמשה", "שמטמאה", "משכב", "ומושב", "וחייבין", "בקרבן"]
def paragraph6 : List String := ["לא", "נחלקו", "אלא", "ביום", "י\"א", "יום", "שב\"ש", "אומרים", "מטמאין", "משכב", "ומושב", "וחייבין", "בקרבן", "ובית", "הלל", "פוטרין", "מקרבן"]

def words : List String := paragraph5 ++ paragraph6
abbrev liableForOffering (shammaiView eleventhDay : Bool) := shammaiView || !eleventhDay

theorem textualCase (s : Bool) :
    ((words.drop 13).take 8 = ["וטבלה", "לערב", "ושמשה", "שמטמאה", "משכב", "ומושב", "וחייבין", "בקרבן"]) ∧
    (liableForOffering s false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 34).take 4 = ["ובית", "הלל", "פוטרין", "מקרבן"]) ∧
    (liableForOffering s true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.EleventhDayOfZiva
