import VerifiedTalmud.Catalog
/-! 62b:1–2. Wife only. Naziriteship. -/
namespace Talmud.StricterWithSlaves
open Catalog

def paragraph1 : List String := ["מתני׳", "חומר", "בעבדים", "מבנשים", "שהוא", "מפר", "נדרי", "אשתו", "ואינו", "מפר", "נדרי", "עבדו", "הפר", "לאשתו", "הפר", "עולמית", "הפר", "לעבדו", "יצא", "לחירות", "ומשלים", "נזירותו:"]
def paragraph2 : List String := ["גמ׳", "ת\"ר", "למה", "רבו", "כופו", "לנזירות", "אבל", "לא", "לנדרים", "ולערכין"]

def words : List String := paragraph1 ++ paragraph2
abbrev annulSlave5559 : Bool := false

theorem textualCase  :
    ((words.drop 4).take 8 = ["שהוא", "מפר", "נדרי", "אשתו", "ואינו", "מפר", "נדרי", "עבדו"]) ∧
    (annulSlave5559 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 3 = ["רבו", "כופו", "לנזירות"]) ∧
    (annulSlave5559 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StricterWithSlaves
