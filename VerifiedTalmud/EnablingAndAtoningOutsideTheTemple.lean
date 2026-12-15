import VerifiedTalmud.Catalog
/-! 25a:11–12. Model the baraita’s transfer of equal treatment between roles. Fix the prohibition of benefit from the enabling offering while alive. Use the birds as the outside enabling case. This is the stated baraita’s inference in a dispute over timing. -/
namespace Talmud.EnablingAndAtoningOutsideTheTemple
open Catalog

def paragraph11 : List String := ["תנאי", "היא", "דתניא", "נאמר", "מכשיר", "ומכפר", "בפנים", "ונאמר", "מכשיר", "ומכפר", "בחוץ"]
def paragraph12 : List String := ["מה", "מכשיר", "ומכפר", "האמור", "בפנים", "עשה", "בו", "מכשיר", "כמכפר", "אף", "מכשיר", "[ומכפר]", "האמור", "בחוץ", "עשה", "מכשיר", "כמכפר:"]

def words : List String := paragraph11 ++ paragraph12
abbrev outsideRule (parallel enablingForbidden : Bool) := parallel && enablingForbidden

theorem textualCase (p : Bool) :
    ((words.drop 3).take 8 = ["נאמר", "מכשיר", "ומכפר", "בפנים", "ונאמר", "מכשיר", "ומכפר", "בחוץ"] ∧
     (words.drop 11).take 9 = ["מה", "מכשיר", "ומכפר", "האמור", "בפנים", "עשה", "בו", "מכשיר", "כמכפר"]) ∧
    (outsideRule p true = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (e : Bool) :
    ((words.drop 20).take 8 = ["אף", "מכשיר", "[ומכפר]", "האמור", "בחוץ", "עשה", "מכשיר", "כמכפר:"]) ∧
    (outsideRule true e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.EnablingAndAtoningOutsideTheTemple
