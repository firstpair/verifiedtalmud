import VerifiedTalmud.Catalog
/-! 107a:19–21. The flag says whether the ruling follows Rabbi Elazar ben Azarya, who allows a dove or pigeon. The flag says whether he remembers specifying the herd. -/
namespace Talmud.UnknownBurntOffering
open Catalog

def paragraph19 : List String := ["פירשתי", "ואיני", "יודע", "מה", "פירשתי", "יביא", "כיום", "מרובה:", "תנא", "כיום", "טוב", "הראשון", "של", "חג", "שחל", "להיות", "בשבת:"]
def paragraph20 : List String := ["מתני׳", "הרי", "עלי", "עולה", "יביא", "כבש", "ר'", "אלעזר", "בן", "עזריה", "אומר", "או", "תור", "או", "בן", "יונה"]
def paragraph21 : List String := ["פירשתי", "מן", "הבקר", "ואיני", "יודע", "מה", "פירשתי", "יביא", "פר", "ועגל", "מן", "הבהמה", "ואיני", "יודע", "מה", "פירשתי", "יביא", "פר", "ועגל", "איל", "שעיר", "גדי", "וטלה", "פירשתי", "ואיני", "יודע", "מה", "פירשתי"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev bring2249 (herdOnly : Bool) : List String := if herdOnly then ["bull", "calf"] else ["bull", "calf", "ram", "goat", "kid", "lamb"]
abbrev minimum2249 (elazar : Bool) : String := if elazar then "bird" else "lamb"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 23).take 4 = ["ר'", "אלעזר", "בן", "עזריה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 18).take 5 = ["הרי", "עלי", "עולה", "יביא", "כבש"]) ∧
    (minimum2249 false = "lamb" ∧ minimum2249 true = "bird") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 33).take 10 = ["פירשתי", "מן", "הבקר", "ואיני", "יודע", "מה", "פירשתי", "יביא", "פר", "ועגל"]) ∧
    ((bring2249 true).length = 2 ∧ (bring2249 false).length = 6) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UnknownBurntOffering
