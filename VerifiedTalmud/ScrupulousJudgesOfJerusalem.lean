import VerifiedTalmud.Catalog
/-! 30a:22–23. The flags mark a litigant and Rabbi Neḥemya’s custom. They heard the litigants and the witnesses, deliberated outside their presence, and brought the litigants back for the verdict. That baraita brings in the witnesses and is not in accordance with Rabbi Natan. -/
namespace Talmud.ScrupulousJudgesOfJerusalem
open Catalog

def paragraph22 : List String := ["לא", "לעולם", "לבעלי", "דינין", "ורבי", "נחמיה", "היא", "דתניא", "רבי", "נחמיה", "אומר", "כך", "היה", "מנהגן", "של", "נקיי", "הדעת", "שבירושלים", "מכניסין", "לבעלי", "דינין", "ושומעין", "דבריהן", "ומכניסין", "את", "העדים", "ושומעין", "דבריהם", "ומוציאין", "אותן", "לחוץ", "ונושאין", "ונותנין", "בדבר", "(גמרו", "את", "הדבר", "מכניסין", "אותן", "כו')"]
def paragraph23 : List String := ["והתניא", "גמרו", "את", "הדבר", "מכניסין", "את", "העדים", "ההיא", "דלא", "כרבי", "נתן"]

def words : List String := paragraph22 ++ paragraph23
abbrev broughtInForVerdict (isLitigant nehemiahView : Bool) : Bool := if nehemiahView then isLitigant else !isLitigant

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((words.drop 8).take 3 = ["רבי", "נחמיה", "אומר"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 49).take 2 = ["כרבי", "נתן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 18).take 8 = ["מכניסין", "לבעלי", "דינין", "ושומעין", "דבריהן", "ומכניסין", "את", "העדים"]) ∧
    (broughtInForVerdict true true = true ∧ broughtInForVerdict false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 41).take 6 = ["גמרו", "את", "הדבר", "מכניסין", "את", "העדים"]) ∧
    (broughtInForVerdict false false = true ∧ broughtInForVerdict true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScrupulousJudgesOfJerusalem
