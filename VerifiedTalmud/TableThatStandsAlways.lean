import VerifiedTalmud.Catalog
/-! 26b:3–4. Of the table it is written “always” (Exodus 25:30), of the candelabrum not; the first flag marks the baraita’s view, the second the candelabrum. Every view warns about the table, and the mishna does not warn about the candelabrum. Since the candelabrum is set opposite the table (Exodus 26:35), the baraita treats it as though “always” were written of it; the mishna reads the verse as fixing its place only. -/
namespace Talmud.TableThatStandsAlways
open Catalog

def paragraph3 : List String := ["גמ׳", "תנא", "הזהרו", "שמא", "תגעו", "בשולחן", "ובמנורה", "ותנא", "דידן", "מ\"ט", "לא", "תני", "מנורה", "שלחן", "כתיב", "ביה", "תמיד", "מנורה", "לא", "כתיב", "בה", "תמיד"]
def paragraph4 : List String := ["ואידך", "כיון", "דכתיב", "(שמות", "כו,", "לה)", "ואת", "המנורה", "נכח", "השלחן", "כמאן", "דכתיב", "בה", "תמיד", "דמי", "ואידך", "ההוא", "לקבוע", "לה", "מקום", "הוא", "דאתא"]

def words : List String := paragraph3 ++ paragraph4
abbrev warnedAbout (byBaraita isLampstand : Bool) : Bool := !isLampstand || byBaraita

theorem textualCase (b : Bool) :
    ((words.drop 13).take 4 = ["שלחן", "כתיב", "ביה", "תמיד"]) ∧
    (warnedAbout b false = true ∧ warnedAbout false true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (l : Bool) :
    ((words.drop 28).take 4 = ["ואת", "המנורה", "נכח", "השלחן"]) ∧
    (warnedAbout true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.TableThatStandsAlways
