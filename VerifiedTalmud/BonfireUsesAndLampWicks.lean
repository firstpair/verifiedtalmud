import VerifiedTalmud.Catalog
/-! 21a:2. The two choices are warmth or light and stove or ground. All four combinations are included. For these materials the lamp restriction remains even when the purpose is illumination in both cases. -/
namespace Talmud.BonfireUsesAndLampWicks
open Catalog

def words : List String := ["ת\"ר", "כל", "אלו", "שאמרו", "אין", "מדליקין", "בהן", "בשבת", "אבל", "עושין", "מהן", "מדורה", "בין", "להתחמם", "כנגדה", "בין", "להשתמש", "לאורה", "בין", "ע\"ג", "קרקע", "בין", "על", "גבי", "כירה", "ולא", "אסרו", "אלא", "לעשות", "מהן", "פתילה", "לנר", "בלבד:"]

abbrev use157 (wick warmth stove : Bool) := !wick && [(true,false),(true,true),(false,false),(false,true)].contains (warmth,stove)

theorem textualCase (w s : Bool) :
    ((words.drop 8).take 10 = ["אבל", "עושין", "מהן", "מדורה", "בין", "להתחמם", "כנגדה", "בין", "להשתמש", "לאורה"] ∧
     (words.drop 18).take 7 = ["בין", "ע\"ג", "קרקע", "בין", "על", "גבי", "כירה"]) ∧
    (use157 false w s = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

theorem consequence (k s : Bool) :
    ((words.drop 25).take 8 = ["ולא", "אסרו", "אלא", "לעשות", "מהן", "פתילה", "לנר", "בלבד:"]) ∧
    (use157 k false s = true ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases s <;> decide

end Talmud.BonfireUsesAndLampWicks
