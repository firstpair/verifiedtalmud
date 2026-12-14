import VerifiedTalmud.Catalog
/-! 22b:9–10. The flags mark Abaye’s answer, an immersion of the man’s own body, and a plain denial of having immersed one vessel inside another. Abaye reads the baraita as speaking of his body; for vessels he is not trusted. Rava has both teachings speak of vessels: the am ha’aretz is trusted when he says he never immersed one vessel inside another, not when he claims a technical immersion through a vessel with a narrow mouth. -/
namespace Talmud.AmHaaretzImmersionTrust
open Catalog

def paragraph9 : List String := ["ואטבילה", "לא", "מהימני", "והתניא", "נאמנין", "עמי", "הארץ", "על", "טהרת", "טבילת", "טמא", "מת"]
def paragraph10 : List String := ["אמר", "אביי", "ל\"ק", "הא", "בגופו", "הא", "בכליו", "רבא", "אמר", "אידי", "ואידי", "בכליו", "ולא", "קשיא", "הא", "דאמר", "מעולם", "לא", "הטבלתי", "כלי", "בתוך", "כלי", "והא", "דאמר", "הטבלתי", "אבל", "לא", "הטבלתי", "בכלי", "שאין", "בפיו", "כשפופרת", "הנוד"]

def words : List String := paragraph9 ++ paragraph10
abbrev trusted (abayeView onBody simpleDenial : Bool) : Bool := if abayeView then onBody else simpleDenial

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 13).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 19).take 1 = ["רבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 4).take 8 = ["נאמנין", "עמי", "הארץ", "על", "טהרת", "טבילת", "טמא", "מת"]) ∧
    (trusted true true s = true ∧ trusted true false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 28).take 6 = ["מעולם", "לא", "הטבלתי", "כלי", "בתוך", "כלי"]) ∧
    (trusted false b true = true ∧ trusted false b false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.AmHaaretzImmersionTrust
