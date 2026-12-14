import VerifiedTalmud.Catalog
/-! 6a:5–6. If the festival is one of the three days before and after, five days in all; if not, seven. Three days before and three after, with the festival between them; counting it within both would count it twice. -/
namespace Talmud.ThreeDaysWithOrWithoutTheFestival
open Catalog

def paragraph5 : List String := ["איבעיא", "להו", "שלשה", "ימים", "הן", "ואידיהן", "או", "דלמא", "הן", "בלא", "אידיהן"]
def paragraph6 : List String := ["ת\"ש", "ר'", "ישמעאל", "אומר", "שלשה", "לפניהם", "ושלשה", "לאחריהן", "אסור", "אי", "ס\"ד", "הן", "ואידיהן", "רבי", "ישמעאל", "יום", "אידיהן", "חשיב", "להו", "מעיקרא", "וחשיב", "להו", "לבסוף"]

def words : List String := paragraph5 ++ paragraph6
abbrev forbiddenDays (includesFestival : Bool) : Nat := if includesFestival then 5 else 7

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 13).take 3 = ["ישמעאל", "אומר", "שלשה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 2).take 4 = ["שלשה", "ימים", "הן", "ואידיהן"]) ∧
    (forbiddenDays true = 5 ∧ forbiddenDays false = 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (before after : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 15).take 5 = ["שלשה", "לפניהם", "ושלשה", "לאחריהן", "אסור"]) ∧
    (before = 3 → after = 3 → before + after + 1 = 7) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThreeDaysWithOrWithoutTheFestival
