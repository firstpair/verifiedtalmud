import VerifiedTalmud.Catalog
/-! 131a:1–2. The flags record what he sees himself and what is only reported to him. The first flag is false for a healthy person; the second is the extension Rava asks about. -/
namespace Talmud.HealthyGiverQuestion
open Catalog

def paragraph1 : List String := ["מגמר", "נמי", "לא", "תגמרו", "מיניה", "דאין", "לדיין", "אלא", "מה", "שעיניו", "רואות"]
def paragraph2 : List String := ["בעי", "רבא", "בבריא", "היאך", "כי", "קא\"ר", "יוחנן", "בן", "ברוקה", "בשכ\"מ", "דבר", "אורותי", "הוא", "אבל", "בבריא", "לא", "או", "דלמא", "אפילו", "בבריא", "נמי"]

def words : List String := paragraph1 ++ paragraph2
abbrev judgeBy (seen reported : Bool) := seen
abbrev applies (deathbed extendedToHealthy : Bool) := deathbed || extendedToHealthy

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 11).take 2 = ["בעי", "רבא"]) else
  if p = «rabbi-yohanan-b-berokah» then decide ((words.drop 17).take 3 = ["יוחנן", "בן", "ברוקה"]) else
  false

theorem textualCase (s r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yohanan-b-berokah» = true ∧
     (words.drop 5).take 6 = ["דאין", "לדיין", "אלא", "מה", "שעיניו", "רואות"]) ∧
    (judgeBy s r = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

theorem consequence (e : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yohanan-b-berokah» = true ∧
     (words.drop 27).take 5 = ["או", "דלמא", "אפילו", "בבריא", "נמי"]) ∧
    (applies false e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.HealthyGiverQuestion
