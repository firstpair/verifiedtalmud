import VerifiedTalmud.Catalog
/-! 52b:13–14. The flag says whether the father wrote a dowry. The Sages made no distinction. -/
namespace Talmud.NoDistinctionByDowry
open Catalog

def paragraph13 : List String := ["ואימא", "דאב", "לירות", "דבעל", "לא", "לירות", "אם", "כן", "אב", "נמי", "מימנע", "ולא", "כתב"]
def paragraph14 : List String := ["ואימא", "היכא", "דכתב", "אב", "לכתוב", "בעל", "היכא", "דלא", "כתב", "אב", "לא", "לכתוב", "בעל", "לא", "פלוג", "רבנן"]

def words : List String := paragraph13 ++ paragraph14
abbrev writes2633 (fatherWrote : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["ואימא", "דאב", "לירות", "דבעל", "לא", "לירות"]) ∧
    (writes2633 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 26).take 3 = ["לא", "פלוג", "רבנן"]) ∧
    (writes2633 true = writes2633 false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoDistinctionByDowry
