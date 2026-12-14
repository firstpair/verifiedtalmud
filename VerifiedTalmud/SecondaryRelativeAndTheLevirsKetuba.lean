import VerifiedTalmud.Catalog
/-! 85a:7–9. The flags mark that she was a secondary relative to the husband and that she has nothing from the first husband. Where the first leaves nothing, the Rabbis enacted payment from the second. If she was a secondary relative to the husband she has nothing even from the levir. -/
namespace Talmud.SecondaryRelativeAndTheLevirsKetuba
open Catalog

def paragraph7 : List String := ["שניות", "מדברי", "סופרים", "וכו':", "בעו", "מיניה", "בני", "בירי", "מרב", "ששת", "שניה", "לבעל", "ולא", "שניה", "ליבם", "יש", "לה", "כתובה", "מיבם", "או", "לא", "כיון", "דאמר", "מר", "כתובתה", "על", "נכסי", "בעלה", "הראשון", "לית", "לה"]
def paragraph8 : List String := ["או", "דלמא", "כיון", "דאילו", "לית", "לה", "מראשון", "תקינו", "לה", "רבנן", "משני", "אית", "לה"]
def paragraph9 : List String := ["אמר", "להו", "רב", "ששת", "תניתוה", "כתובתה", "על", "נכסי", "בעלה", "הראשון", "ואם", "היתה", "שניה", "לבעל", "אפי'", "מיבם", "אין", "לה"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev fromLevir (secondaryToHusband noneFromFirst : Bool) : Bool := noneFromFirst && !secondaryToHusband

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 8).take 2 = ["מרב", "ששת"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 33).take 9 = ["כיון", "דאילו", "לית", "לה", "מראשון", "תקינו", "לה", "רבנן", "משני"]) ∧
    (fromLevir false n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 49).take 9 = ["כתובתה", "על", "נכסי", "בעלה", "הראשון", "ואם", "היתה", "שניה", "לבעל"]) ∧
    (fromLevir true n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.SecondaryRelativeAndTheLevirsKetuba
