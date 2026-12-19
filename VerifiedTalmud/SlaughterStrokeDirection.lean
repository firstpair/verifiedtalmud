import VerifiedTalmud.Catalog
/-! 30b:12. Treat the required length for a single stroke as a positive input, without deciding its later interpretation for two necks. In the back-and-forth case the stated rule allows even a scalpel. Hold other requirements fixed. -/
namespace Talmud.SlaughterStrokeDirection
open Catalog

def words : List String := ["היה", "שוחט", "והתיז", "ב'", "ראשין", "בבת", "אחת", "אם", "יש", "בסכין", "מלא", "צואר", "אחד", "כשרה", "בד\"א", "בזמן", "שהוליך", "ולא", "הביא", "או", "הביא", "ולא", "הוליך", "אבל", "אם", "הוליך", "והביא", "אפי'", "כל", "שהוא", "אפי'", "באיזמל", "כשרה:"]

def adequate (returns : Bool) (blade required : Nat) :=
  decide (0 < blade) && (returns || decide (required ≤ blade))

theorem textualCase (b m : Nat) (h : 0 < m) :
    ((words.drop 15).take 8 = ["בזמן", "שהוליך", "ולא", "הביא", "או", "הביא", "ולא", "הוליך"]) ∧
    (adequate false b m = true ↔ m ≤ b) := by
  refine ⟨by decide, ?_⟩
  simp [adequate]
  omega

theorem consequence (b m : Nat) (hb : 0 < b) (hm : b < m) :
    ((words.drop 23).take 10 = ["אבל", "אם", "הוליך", "והביא", "אפי'", "כל", "שהוא", "אפי'", "באיזמל", "כשרה:"]) ∧
    (adequate true b m = true ∧ adequate false b m = false) := by
  refine ⟨by decide, ?_⟩
  simp [adequate, hb, Nat.not_le.mpr hm]

end Talmud.SlaughterStrokeDirection
