import VerifiedTalmud.Catalog
/-! 49a:8. The first flag marks the kedusha of the order of prayers, the second “May His great name be blessed” after aggada. Either sustains it. The first flag marks order, the second darkness. Where there are orders, light shines from the darkness. -/
namespace Talmud.KedushaDesidraAndOrderInTheDarkness
open Catalog

def words : List String := ["ואלא", "עלמא", "אמאי", "קא", "מקיים", "אקדושה", "דסידרא", "ואיהא", "שמיה", "רבא", "דאגדתא", "שנא'", "(איוב", "י,", "כב)", "ארץ", "עפתה", "כמו", "אופל", "צלמות", "ולא", "סדרים", "הא", "יש", "סדרים", "תופיע", "מאופל"]

abbrev worldEndures (kedushaDesidra yeheiShmei : Bool) : Bool := kedushaDesidra || yeheiShmei
abbrev light (orders darkness : Bool) : Bool := orders || !darkness

theorem textualCase (y k : Bool) :
    ((words.drop 5).take 2 = ["אקדושה", "דסידרא"]) ∧
    (worldEndures true y = true ∧ worldEndures k true = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases k <;> decide

theorem consequence (d : Bool) :
    ((words.drop 22).take 5 = ["הא", "יש", "סדרים", "תופיע", "מאופל"]) ∧
    (light true d = true ∧ light false true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.KedushaDesidraAndOrderInTheDarkness
