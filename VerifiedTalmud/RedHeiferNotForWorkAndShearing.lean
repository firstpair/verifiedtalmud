import VerifiedTalmud.Catalog
/-! 25a:9–10. The verse applies working and shearing to both; either is forbidden. The Rabbis did not decree for a rare case; the second flag marks a common case. -/
namespace Talmud.RedHeiferNotForWorkAndShearing
open Catalog

def paragraph9 : List String := ["שאני", "פרה", "דלאו", "בת", "גיזה", "היא", "והתניא", "(דברים", "טו,", "יט)", "לא", "תעבוד", "בבכור", "שורך", "ולא", "תגוז", "בכור", "צאנך", "ואין", "לי", "אלא", "שור", "בעבודה", "וצאן", "בגיזה", "מנין", "ליתן", "את", "האמור", "של", "זה", "בזה", "ואת", "האמור", "של", "זה", "בזה", "ת\"ל", "לא", "תעבוד", "ולא", "תגוז"]
def paragraph10 : List String := ["אלא", "שאני", "פרה", "דקדשי", "בדק", "הבית", "היא", "והאמר", "רבי", "אלעזר", "קדשי", "בדק", "הבית", "אסורין", "בגיזה", "ועבודה", "מדרבנן", "והאיכא", "איסורא", "דרבנן", "אלא", "שאני", "פרה", "דלא", "שכיחא"]

def words : List String := paragraph9 ++ paragraph10
abbrev forbiddenFirstborn (shearing working : Bool) := shearing || working
abbrev rabbinicBan (templeProperty common : Bool) := templeProperty && common

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 49).take 3 = ["והאמר", "רבי", "אלעזר"]) else
  false

theorem textualCase (w s : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 25).take 7 = ["מנין", "ליתן", "את", "האמור", "של", "זה", "בזה"]) ∧
    (forbiddenFirstborn true w = true ∧ forbiddenFirstborn s true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 62).take 5 = ["אלא", "שאני", "פרה", "דלא", "שכיחא"]) ∧
    (rabbinicBan t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.RedHeiferNotForWorkAndShearing
