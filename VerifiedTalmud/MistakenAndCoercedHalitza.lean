import VerifiedTalmud.Catalog
/-! 106a:11–12. Story context. Ḥalitza valid, bill invalid. -/
namespace Talmud.MistakenAndCoercedHalitza
open Catalog

def paragraph11 : List String := ["אמר", "ליה", "אבוך", "היכא", "א\"ל", "במתא", "אימך", "היכא", "א\"ל", "במתא", "יהיב", "בהו", "עיניה", "ושכיבן:"]
def paragraph12 : List String := ["ת\"ר", "חליצה", "מוטעת", "כשרה", "גט", "מוטעה", "פסול", "חליצה", "מעושית", "פסולה", "גט", "מעושה", "כשר", "היכי", "דמי", "אי", "דאמר", "רוצה", "אני", "אפי'", "חליצה", "נמי", "ואי", "לא", "אמר", "רוצה", "אני", "גט", "נמי", "לא"]

def words : List String := paragraph11 ++ paragraph12
abbrev valid3264 (halitza mistaken : Bool) : Bool := if halitza then mistaken else !mistaken

theorem textualCase  :
    ((words.drop 10).take 4 = ["יהיב", "בהו", "עיניה", "ושכיבן:"]) ∧
    (valid3264 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 6 = ["חליצה", "מוטעת", "כשרה", "גט", "מוטעה", "פסול"]) ∧
    (valid3264 false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MistakenAndCoercedHalitza
