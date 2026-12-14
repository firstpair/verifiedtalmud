import VerifiedTalmud.Catalog
/-! 37b:16–17. The first flag marks food changed from its natural state, the second a change made by fire. Food is compared to water, which is unchanged by fire. Grinding changes the wheat, but not by fire, so on this proposal ground wheat is still like water. The Gemara then asks whether fire is written at all; the model records only the proposal. -/
namespace Talmud.RoastedAndGroundWheatOfGentiles
open Catalog

def paragraph16 : List String := ["אלא", "מעתה", "חטין", "ועשאן", "קליות", "ה\"נ", "דאסורין", "וכי", "תימא", "ה\"נ", "והתניא", "חיטין", "ועשאן", "קליות", "מותרין", "אלא", "כמים", "מה", "מים", "שלא", "נשתנו", "מברייתן", "אף", "אוכל", "שלא", "נשתנה", "מברייתו"]
def paragraph17 : List String := ["אלא", "מעתה", "חיטין", "וטחנן", "ה\"נ", "דאסורין", "וכי", "תימא", "ה\"נ", "והתניא", "חיטין", "ועשאן", "קליות", "הקמחים", "והסלתות", "שלהן", "מותרין", "אלא", "כמים", "מה", "מים", "שלא", "נשתנו", "מברייתן", "ע\"י", "האור", "אף", "אוכל", "שלא", "נשתנה", "מברייתו", "ע\"י", "האור"]

def words : List String := paragraph16 ++ paragraph17
abbrev permittedFood (changed byFire : Bool) : Bool := changed && byFire

theorem textualCase  :
    ((words.drop 10).take 5 = ["והתניא", "חיטין", "ועשאן", "קליות", "מותרין"]) ∧
    (permittedFood true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 40).take 4 = ["הקמחים", "והסלתות", "שלהן", "מותרין"]) ∧
    (permittedFood true false = false ∧ permittedFood false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RoastedAndGroundWheatOfGentiles
