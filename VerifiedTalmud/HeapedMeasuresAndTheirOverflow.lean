import VerifiedTalmud.Catalog
/-! 90a:3–4. The flag says the measure is the High Priest’s. All were heaped except the High Priest’s, whose heap was inside it. The flag says the measure is for liquids. The overflow of liquid measures is sacred, that of dry measures non-sacred. -/
namespace Talmud.HeapedMeasuresAndTheirOverflow
open Catalog

def paragraph3 : List String := ["מתני׳", "כל", "מדות", "שבמקדש", "היו", "נגדשות", "חוץ", "משל", "כהן", "גדול", "שהיה", "גודשה", "לתוכה"]
def paragraph4 : List String := ["מדת", "הלח", "בירוציהן", "קדש", "ומדת", "היבש", "בירוציהן", "חול"]

def words : List String := paragraph3 ++ paragraph4
abbrev heaped (highPriests : Bool) : Bool := !highPriests
abbrev overflowSacred (liquid : Bool) : Bool := liquid

theorem textualCase (h : Bool) :
    ((words.drop 1).take 9 = ["כל", "מדות", "שבמקדש", "היו", "נגדשות", "חוץ", "משל", "כהן", "גדול"]) ∧
    (heaped false = true ∧ heaped true = false ∧ (∀ h : Bool, heaped h = true → h = false)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (l : Bool) :
    ((words.drop 13).take 8 = ["מדת", "הלח", "בירוציהן", "קדש", "ומדת", "היבש", "בירוציהן", "חול"]) ∧
    (overflowSacred true = true ∧ overflowSacred false = false ∧ (∀ l : Bool, overflowSacred l = true → l = true)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.HeapedMeasuresAndTheirOverflow
