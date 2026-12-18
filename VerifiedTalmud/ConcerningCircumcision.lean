import VerifiedTalmud.Catalog
/-! 7b:1–2. The flag says whether “concerning” can refer to the future. The circumcision blessing. -/
namespace Talmud.ConcerningCircumcision
open Catalog

def paragraph1 : List String := ["כי", "פליגי", "בעל", "ביעור", "מר", "סבר", "מעיקרא", "משמע", "ומ\"ס", "להבא", "משמע"]
def paragraph2 : List String := ["מיתיבי", "ברוך", "אשר", "קדשנו", "במצותיו", "וצונו", "על", "המילה"]

def words : List String := paragraph1 ++ paragraph2
abbrev future3165 (al : Bool) : Bool := al

theorem textualCase  :
    ((words.drop 0).take 4 = ["כי", "פליגי", "בעל", "ביעור"]) ∧
    (future3165 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 3 = ["וצונו", "על", "המילה"]) ∧
    (future3165 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConcerningCircumcision
