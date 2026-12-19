import VerifiedTalmud.Catalog
/-! 70a:14. Even one. The flag says whether some remains; fit. -/
namespace Talmud.CrushedTesticleDefined
open Catalog

def words : List String := ["ואי", "זהו", "פצוע", "דכא", "כל", "שנפצעו", "הביצים", "שלו", "ואפילו", "אחת", "מהן", "וכרות", "שפכה", "כל", "שנכרת", "הגיד", "ואם", "נשתייר", "מעטרה", "אפי'", "כחוט", "השערה", "כשר:"]

abbrev fit5085 (remnant : Bool) : Bool := remnant

theorem textualCase  :
    ((words.drop 4).take 7 = ["כל", "שנפצעו", "הביצים", "שלו", "ואפילו", "אחת", "מהן"]) ∧
    (fit5085 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 7 = ["ואם", "נשתייר", "מעטרה", "אפי'", "כחוט", "השערה", "כשר:"]) ∧
    (fit5085 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CrushedTesticleDefined
