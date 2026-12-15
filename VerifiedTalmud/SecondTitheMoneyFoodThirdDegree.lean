import VerifiedTalmud.Catalog
/-! 33a:14. The first flag marks food bought with second-tithe money, the second Rabbi Meir’s view. Such food can take third-degree impurity from hands, unless one follows Rabbi Meir. It is not in accordance with Rabbi Meir (ר"מ), so food bought with tithe money is impure in the third degree. -/
namespace Talmud.SecondTitheMoneyFoodThirdDegree
open Catalog

def words : List String := ["א\"ר", "נחמן", "אמר", "רבה", "בר", "אבוה", "הכא", "בחולין", "שלקחן", "בכסף", "מעשר", "עסקינן", "ודלא", "כר\"מ", "דתנן"]

abbrev thirdDegreeImpure (titheMoney followsMeir : Bool) : Bool := titheMoney && !followsMeir

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 0).take 2 = ["א\"ר", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 2).take 4 = ["אמר", "רבה", "בר", "אבוה"]) else
  if p = «rabbi-meir» then decide ((words.drop 13).take 1 = ["כר\"מ"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 7).take 5 = ["בחולין", "שלקחן", "בכסף", "מעשר", "עסקינן"]) ∧
    (thirdDegreeImpure true m = !m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 12).take 2 = ["ודלא", "כר\"מ"]) ∧
    (thirdDegreeImpure true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SecondTitheMoneyFoodThirdDegree
