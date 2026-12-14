import VerifiedTalmud.Catalog
/-! 74b:10–11. The death penalty for teruma outweighs the tithe’s stringencies; with death (first flag) teruma is stricter. “Soul”: the food equal for every soul is tithe, so the immersion verse speaks of tithe; the first flag marks food equal for all. -/
namespace Talmud.TerumaStricterByDeath
open Catalog

def paragraph10 : List String := ["אפי'", "הכי", "מיתה", "עדיפא"]
def paragraph11 : List String := ["רבא", "אמר", "בלא", "מיתה", "עדיפא", "נמי", "לא", "מצית", "אמרת", "אמר", "קרא", "נפש", "איזהו", "דבר", "ששוה", "בכל", "נפש", "הוי", "אומר", "זה", "מעשר"]

def words : List String := paragraph10 ++ paragraph11
abbrev terumaStricter (deathPenalty otherStringencies : Bool) := deathPenalty || otherStringencies
abbrev verseMeansTithe (equalForAll ravaReading : Bool) := equalForAll && ravaReading

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 4).take 3 = ["רבא", "אמר", "בלא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 1).take 3 = ["הכי", "מיתה", "עדיפא"]) ∧
    (terumaStricter true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 16).take 9 = ["איזהו", "דבר", "ששוה", "בכל", "נפש", "הוי", "אומר", "זה", "מעשר"]) ∧
    (verseMeansTithe true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TerumaStricterByDeath
