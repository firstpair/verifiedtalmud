import VerifiedTalmud.Catalog
/-! 85b:2. Shmuel follows Rabbi Yohanan HaSandlar at 85b:1. Paragraph 2 proposes restricting his endorsement of Rabbi Yohanan ben Nuri to the surplus issue. The flags mark agreement on surplus and on binding future earnings. Compare the scopes of endorsement. The next paragraph challenges the wording of the narrower reading. -/
namespace Talmud.LimitingTheRulingToSurplus
open Catalog

def words : List String := ["וכי", "תימא", "כי", "קאמר", "הלכה", "כר'", "יוחנן", "בן", "נורי", "על", "העדפה", "הוא", "דקאמר"]

def context85bp1 : List String := ["הרי", "זו", "עושה", "ואוכלת", "והמותר", "רבי", "מאיר", "אומר", "הקדש", "רבי", "יוחנן", "הסנדלר", "אומר", "חולין", "ואמר", "שמואל", "הלכה", "כר'", "יוחנן", "הסנדלר", "אלמא", "אין", "אדם", "מקדיש", "דבר", "שלא", "בא", "לעולם"]
def context85bp2 : List String := ["וכי", "תימא", "כי", "קאמר", "הלכה", "כר'", "יוחנן", "בן", "נורי", "על", "העדפה", "הוא", "דקאמר"]
abbrev wide2073 (surplus future : Bool) := surplus && future
abbrev narrow2073 (surplus _future : Bool) := surplus
def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context85bp1.drop 15).take 1 = ["שמואל"]) else
  if p = «rabbi-yohanan-hasandlar» then decide ((context85bp1.drop 9).take 3 = ["רבי", "יוחנן", "הסנדלר"]) else
  if p = «rabbi-yohanan-b-nuri» then decide ((context85bp2.drop 5).take 4 = ["כר'", "יוחנן", "בן", "נורי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yohanan-hasandlar» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 0).take 9 = ["וכי", "תימא", "כי", "קאמר", "הלכה", "כר'", "יוחנן", "בן", "נורי"] ∧
     (words.drop 9).take 4 = ["על", "העדפה", "הוא", "דקאמר"]) ∧
    (narrow2073 s false = true ∧ wide2073 s false = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s f : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yohanan-hasandlar» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 9).take 4 = ["על", "העדפה", "הוא", "דקאמר"]) ∧
    (narrow2073 s f ≠ wide2073 s f ↔ s = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

end Talmud.LimitingTheRulingToSurplus
