import VerifiedTalmud.Catalog
/-! 34a:3–5. The goring reduced a two-hundred-dinar ox by fifty; it now stands at four hundred, where uninjured it would stand at eight hundred. With appreciation the time of the injury governs, so the loss counted is fifty, not four hundred. The same rule applies to the ox that did the damage: appreciation is measured at the time of the injury, depreciation at the time of trial. The values are illustrative. -/
namespace Talmud.InjuredOxThatAppreciated
open Catalog

def paragraph3 : List String := ["ת\"ר", "שור", "שוה", "מאתים", "שנגח", "שור", "שוה", "מאתים", "וחבל", "בו", "בחמשים", "זוז", "ושבח", "ועמד", "על", "ארבע", "מאות", "זוז", "שאלמלא", "(לא)", "הזיקו", "היה", "עומד", "על", "שמנה", "מאות", "זוז", "נותן", "כשעת", "הנזק"]
def paragraph4 : List String := ["כחש", "כשעת", "העמדה", "בדין"]
def paragraph5 : List String := ["שבח", "מזיק", "נותן", "לו", "כשעת", "הנזק", "כחש", "כשעת", "העמדה", "בדין"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev assessed (improved : Bool) (atDamage atTrial : Nat) : Nat := if improved then atDamage else atTrial

theorem textualCase  :
    ((words.drop 12).take 6 = ["ושבח", "ועמד", "על", "ארבע", "מאות", "זוז"] ∧
     (words.drop 27).take 3 = ["נותן", "כשעת", "הנזק"]) ∧
    (assessed true (200 - 150) (800 - 400) = 50) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 34).take 6 = ["שבח", "מזיק", "נותן", "לו", "כשעת", "הנזק"]) ∧
    (assessed true 200 300 = 200 ∧ assessed false 200 150 = 150) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InjuredOxThatAppreciated
