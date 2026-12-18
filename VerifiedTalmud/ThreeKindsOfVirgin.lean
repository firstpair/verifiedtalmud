import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 8b:10–12. The numbers stand for kinds: 0 a woman, 1 ground, 2 a sycamore; the flag says she or it was already used (had intercourse, was worked, was felled). Three kinds count as virgin while unused. The baraita is cited by Rav Kahana. The first flag says the sycamore is a virgin one, the second that it is the Sabbatical Year. Felling a virgin sycamore promotes growth, so it is agricultural work forbidden then. -/
namespace Talmud.ThreeKindsOfVirgin
open Catalog

def paragraph10 : List String := ["איני", "והאמר", "רב", "כהנא", "תנא", "ג'", "בתולות", "הן", "בתולת", "אדם", "בתולת", "קרקע", "בתולת", "שקמה", "בתולת", "אדם", "כל", "זמן", "שלא", "נבעלה", "נפקא", "מינה", "לכ\"ג", "א\"נ", "לכתובתה", "מאתים"]
def paragraph11 : List String := ["בתולת", "קרקע", "כ\"ז", "שלא", "נעבדה", "נפקא", "מינה", "לנחל", "איתן", "א\"נ", "למקח", "וממכר"]
def paragraph12 : List String := ["בתולת", "שקמה", "כ\"ז", "שלא", "נקצצה", "נפקא", "מינה", "למקח", "וממכר", "אי", "נמי", "למקצצה", "בשביעית", "כדתנן", "אין", "קוצצין", "בתולת", "שקמה", "בשביעית", "מפני", "שהיא", "עבודה", "ואם", "איתא", "ליתני", "נמי", "הא"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev virgin (kind : Nat) (used : Bool) : Bool := kind < 3 && !used
abbrev mayFell (virginTree seventh : Bool) : Bool := !(virginTree && seventh)


def participant (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((paragraph10.drop 2).take 2 = ["רב", "כהנא"]) else
  false

theorem textualCase  :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    (((words.drop 8).take 6 = ["בתולת", "אדם", "בתולת", "קרקע", "בתולת", "שקמה"]) ∧
    (((List.range 5).filter (fun k => virgin k false)).length = 3 ∧ virgin 1 true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v s : Bool) :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    (((words.drop 52).take 8 = ["אין", "קוצצין", "בתולת", "שקמה", "בשביעית", "מפני", "שהיא", "עבודה"]) ∧
    (mayFell v s = false ↔ v = true ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases v <;> cases s <;> decide

end Talmud.ThreeKindsOfVirgin
