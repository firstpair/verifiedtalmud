import VerifiedTalmud.Catalog
/-! 104a:5. Restrict the comparison to the three named sources and let false denote Shabbat. Read the two cistern permissions as extending to Festivals. The well has a Festival permission alone in this comparison. -/
namespace Talmud.TheTempleWheelsAndTheFestivalWell
open Catalog

def words : List String := ["מתני׳", "בוזקין", "מלח", "על", "גבי", "כבש", "בשביל", "שלא", "יחליקו", "וממלאין", "מבור", "הגולה", "ומבור", "הגדול", "בגלגל", "בשבת", "ומבאר", "הקר", "ביום", "טוב:"]

inductive Place1516 where | exiles | great | heker deriving DecidableEq
abbrev draw1516 (p : Place1516) (festival : Bool) := match p with | .heker => festival | _ => true

theorem textualCase (p : Place1516) :
    ((words.drop 9).take 7 = ["וממלאין", "מבור", "הגולה", "ומבור", "הגדול", "בגלגל", "בשבת"]) ∧
    (draw1516 p false = true ↔ p = .exiles ∨ p = .great) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Place1516) :
    ((words.drop 14).take 6 = ["בגלגל", "בשבת", "ומבאר", "הקר", "ביום", "טוב:"]) ∧
    (draw1516 p true ≠ draw1516 p false ↔ p = .heker) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheTempleWheelsAndTheFestivalWell
