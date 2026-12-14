import VerifiedTalmud.Catalog
/-! 51b:3–5. No oath is taken on the claim of a minor. The first flag marks an adult claimant, the second a partial admission. An adult, called a minor because he knows little of his father’s affairs. The first flag marks an adult, the second that the claim concerns his father’s affairs. -/
namespace Talmud.ClaimOfTheMinorSon
open Catalog

def paragraph3 : List String := ["ורבי", "אליעזר", "בן", "יעקב", "לית", "ליה", "משיב", "אבידה", "פטור", "אמר", "רב", "בטוענו", "קטן"]
def paragraph4 : List String := ["קטן", "מידי", "מששא", "אית", "ביה", "והתנן", "אין", "נשבעין", "על", "טענת", "חרש", "שוטה", "וקטן"]
def paragraph5 : List String := ["מאי", "קטן", "גדול", "ואמאי", "קרי", "ליה", "קטן", "דלגבי", "מילי", "דאביו", "קטן", "הוא"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev mustSwear (claimantAdult admitsPart : Bool) := claimantAdult && admitsPart
abbrev calledMinor (adult aboutFathersAffairs : Bool) := adult && aboutFathersAffairs

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 9).take 3 = ["אמר", "רב", "בטוענו"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 18).take 8 = ["והתנן", "אין", "נשבעין", "על", "טענת", "חרש", "שוטה", "וקטן"]) ∧
    (mustSwear false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 26).take 7 = ["מאי", "קטן", "גדול", "ואמאי", "קרי", "ליה", "קטן"]) ∧
    (calledMinor true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ClaimOfTheMinorSon
