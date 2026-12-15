import VerifiedTalmud.Catalog
/-! 17a:9–11. Assume a valid scroll, suitable language and ordinary reading intent. Separate interruption from reversing order. Group writing, exposition and proofreading together. Assume the ordinary reading case already has intent. -/
namespace Talmud.OrderInterruptionsAndDirectedReading
open Catalog

def paragraph9 : List String := ["מתני׳", "הקורא", "את", "המגילה", "למפרע", "לא", "יצא", "קראה", "על", "פה", "קראה", "תרגום", "בכל", "לשון", "לא", "יצא", "אבל", "קורין", "אותה", "ללועזות", "בלעז", "והלועז", "ששמע", "אשורית", "יצא"]
def paragraph10 : List String := ["קראה", "סירוגין", "ומתנמנם", "יצא", "היה", "כותבה", "דורשה", "ומגיהה", "אם", "כוון", "לבו", "יצא", "ואם", "לאו", "לא", "יצא"]
def paragraph11 : List String := ["היתה", "כתובה", "בסם", "ובסיקרא", "ובקומוס", "ובקנקנתום", "על", "הנייר", "ועל", "הדפתרא", "לא", "יצא", "עד", "שתהא", "כתובה", "אשורית", "על", "הספר", "ובדיו:"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev fulfills (ordered _paused editing intent : Bool) := ordered && (!editing || intent)

theorem textualCase (o : Bool) :
    ((words.drop 1).take 6 = ["הקורא", "את", "המגילה", "למפרע", "לא", "יצא"] ∧
     (words.drop 25).take 4 = ["קראה", "סירוגין", "ומתנמנם", "יצא"]) ∧
    (fulfills o true false true = fulfills o false false true ∧ (fulfills o true false true = true ↔ o = true)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o p e : Bool) :
    ((words.drop 29).take 12 = ["היה", "כותבה", "דורשה", "ומגיהה", "אם", "כוון", "לבו", "יצא", "ואם", "לאו", "לא", "יצא"]) ∧
    (fulfills o p e true ≠ fulfills o p e false ↔ o = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases p <;> cases e <;> decide

end Talmud.OrderInterruptionsAndDirectedReading
