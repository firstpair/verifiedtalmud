import VerifiedTalmud.Catalog
/-! 30b:1–2. A halakha. Asked. -/
namespace Talmud.DisputeWithRabbiYose
open Catalog

def paragraph1 : List String := ["קא", "משמע", "לן", "הלכה"]
def paragraph2 : List String := ["איבעיא", "להו", "פליגי", "רבנן", "עליה", "דר'", "יוסי", "או", "לא", "פליגי", "ואם", "תימצי", "לומר", "פליגי", "ארישא", "או", "אסיפא", "ת\"ש", "כיצד", "אמרו", "האיש", "מגלח", "על", "נזירות", "אביו"]

def words : List String := paragraph1 ++ paragraph2
abbrev asked4365 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 9).take 2 = ["דר'", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 4 = ["קא", "משמע", "לן", "הלכה"]) ∧
    (asked4365 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 6).take 8 = ["פליגי", "רבנן", "עליה", "דר'", "יוסי", "או", "לא", "פליגי"]) ∧
    (asked4365 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DisputeWithRabbiYose
