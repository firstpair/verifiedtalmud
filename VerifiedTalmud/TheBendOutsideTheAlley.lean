import VerifiedTalmud.Catalog
/-! 14a:17. With the beam itself inside, measure the outward bend as a positive distance past the alley edge. Treating the beam as straight leaves each point strictly beyond the edge outside the permitted extent. -/
namespace Talmud.TheBendOutsideTheAlley
open Catalog

def words : List String := ["הא", "נמי", "פשיטא", "היא", "בתוך", "מבוי", "ועקמומיתה", "חוץ", "למבוי", "איצטריכא", "ליה", "מהו", "דתימא", "ליחוש", "דילמא", "אתי", "לאמשוכי", "בתרה", "קמ\"ל:"]

abbrev limit411 (edge _bend : Nat) := edge

theorem textualCase (n d : Nat) :
    ((words.drop 3).take 6 = ["היא", "בתוך", "מבוי", "ועקמומיתה", "חוץ", "למבוי"]) ∧
    (0 < d → limit411 n d < n+d) := by
  refine ⟨by decide, ?_⟩
  unfold limit411; omega

theorem consequence (n x d : Nat) :
    ((words.drop 11).take 8 = ["מהו", "דתימא", "ליחוש", "דילמא", "אתי", "לאמשוכי", "בתרה", "קמ\"ל:"]) ∧
    (0 < x → x ≤ d → ¬ (n+x ≤ limit411 n d)) := by
  refine ⟨by decide, ?_⟩
  unfold limit411; omega

end Talmud.TheBendOutsideTheAlley
