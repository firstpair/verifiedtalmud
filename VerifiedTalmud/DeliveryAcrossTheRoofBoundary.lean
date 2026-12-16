import VerifiedTalmud.Catalog
/-! 79a:1. Under the Mishnah’s assumptions entry into the roof airspace is decisive for the upward throw. The other flag describes exit from that space. For the downward throw the exit is decisive even when the document is later erased or burned. Compare the two boundary tests before considering further qualifications. -/
namespace Talmud.DeliveryAcrossTheRoofBoundary
open Catalog

def words : List String := ["מתני׳", "היתה", "עומדת", "על", "ראש", "הגג", "וזרקו", "לה", "כיון", "שהגיע", "לאויר", "הגג", "הרי", "זו", "מגורשת", "הוא", "מלמעלה", "והיא", "מלמטה", "וזרקו", "לה", "כיון", "שיצא", "מרשות", "הגג", "נמחק", "או", "נשרף", "הרי", "זו", "מגורשת:"]

abbrev delivered617 (recipientAbove entered exited : Bool) := if recipientAbove then entered else exited

theorem textualCase (e x : Bool) :
    ((words.drop 8).take 7 = ["כיון", "שהגיע", "לאויר", "הגג", "הרי", "זו", "מגורשת"]) ∧
    (delivered617 true e x = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases x <;> decide

theorem consequence (e x : Bool) :
    ((words.drop 21).take 10 = ["כיון", "שיצא", "מרשות", "הגג", "נמחק", "או", "נשרף", "הרי", "זו", "מגורשת:"]) ∧
    (delivered617 true e x ≠ delivered617 false e x ↔ e ≠ x) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases x <;> decide

end Talmud.DeliveryAcrossTheRoofBoundary
