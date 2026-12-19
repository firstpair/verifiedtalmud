import VerifiedTalmud.Catalog
/-! 13a:10. Assume the other requirements for liability. Entry to the sanctuary is an independent listed act. Varying entry makes a difference to the personal-impurity ground only when that ground was otherwise absent. Hold consumption of a sacrificial portion fixed and exclude forbidden fat, blood, lateness and improper intent. Test for the presence of a listed ground without counting cumulative penalties. -/
namespace Talmud.ImpurityOfTheEaterAndOfTheOffering
open Catalog

def words : List String := ["הטמא", "שאכל", "את", "הקדש", "והבא", "אל", "המקדש", "טמא", "ואוכל", "חלב", "ודם", "ונותר", "ופגול", "וטמא"]

def personGround (impure eatingSacred entering : Bool) := impure && (eatingSacred || entering)
def foodGround (fat blood late improper impureFood : Bool) := fat || blood || late || improper || impureFood

theorem textualCase (unclean eat : Bool) :
    ((words.drop 0).take 8 = ["הטמא", "שאכל", "את", "הקדש", "והבא", "אל", "המקדש", "טמא"]) ∧
    (personGround unclean eat true ≠ personGround unclean eat false ↔ unclean = true ∧ eat = false) := by
  refine ⟨by decide, ?_⟩
  cases unclean <;> cases eat <;> decide

theorem consequence (eater portion : Bool) :
    ((words.drop 8).take 6 = ["ואוכל", "חלב", "ודם", "ונותר", "ופגול", "וטמא"]) ∧
    (personGround eater true false ≠ foodGround false false false false portion ↔ eater ≠ portion) := by
  refine ⟨by decide, ?_⟩
  cases eater <;> cases portion <;> decide

end Talmud.ImpurityOfTheEaterAndOfTheOffering
