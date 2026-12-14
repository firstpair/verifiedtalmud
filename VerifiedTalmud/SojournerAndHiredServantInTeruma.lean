import VerifiedTalmud.Catalog
/-! 70a:19–21. The baraita reads the sojourner as a Hebrew slave acquired permanently and the hired servant as one acquired for six years; neither may eat teruma. The flags mark these two kinds of acquisition. Without it one would have read “sojourner” as the six-year slave and allowed the permanent one; “hired servant” teaches that even the permanently acquired slave may not eat. Only a person with neither status eats. -/
namespace Talmud.SojournerAndHiredServantInTeruma
open Catalog

def paragraph19 : List String := ["הי", "מופנה", "אי", "דתרומה", "מצרך", "צריכי", "דתניא", "תושב", "זה", "קנוי", "קנין", "עולם", "שכיר", "זה", "קנוי", "קנין", "שנים"]
def paragraph20 : List String := ["ויאמר", "תושב", "ואל", "יאמר", "שכיר", "ואני", "אומר", "קנוי", "קנין", "עולם", "אינו", "אוכל", "קנוי", "קנין", "שנים", "לא", "כל", "שכן"]
def paragraph21 : List String := ["אילו", "כן", "הייתי", "אומר", "תושב", "זה", "קנוי", "קנין", "שנים", "אבל", "קנוי", "קנין", "עולם", "אוכל", "בא", "שכיר", "ולימד", "על", "תושב", "שאף", "על", "פי", "שקנוי", "קנין", "עולם", "אין", "אוכל"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev eatsTeruma (permanentSlave sixYearSlave : Bool) : Bool := !(permanentSlave || sixYearSlave)

theorem textualCase  :
    ((words.drop 7).take 10 = ["תושב", "זה", "קנוי", "קנין", "עולם", "שכיר", "זה", "קנוי", "קנין", "שנים"]) ∧
    (eatsTeruma true false = false ∧ eatsTeruma false true = false ∧ eatsTeruma false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p y : Bool) :
    ((words.drop 49).take 13 = ["בא", "שכיר", "ולימד", "על", "תושב", "שאף", "על", "פי", "שקנוי", "קנין", "עולם", "אין", "אוכל"]) ∧
    (eatsTeruma p y = true ↔ p = false ∧ y = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases y <;> decide

end Talmud.SojournerAndHiredServantInTeruma
