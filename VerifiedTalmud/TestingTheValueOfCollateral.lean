import VerifiedTalmud.Catalog
/-! 43b:11. On the initial explanation of Rabbi Eliezer and Rabbi Akiva, contrast bearing the full loss under Shmuel’s rule with deducting only the pledge value. Equal value cannot separate the calculations. The answer moves to Rabbi Yitzḥak’s question of a creditor’s acquisition. Compare no offset if the creditor bears no loss with full offset if he bears the whole value. Even equal security now leaves a difference for a positive loan. -/
namespace Talmud.TestingTheValueOfCollateral
open Catalog

def words : List String := ["היכי", "דמי", "אי", "דשוי", "שיעור", "זוזי"]

def context43bp9 : List String := ["לימא", "כתנאי", "המלוה", "את", "חבירו", "על", "המשכון", "ואבד", "המשכון", "ישבע", "ויטול", "את", "מעותיו", "דברי", "רבי", "אליעזר", "רבי", "עקיבא", "אומר", "יכול", "הוא", "שיאמר", "לו", "כלום", "הלויתני", "אלא", "על", "המשכון", "אבד", "המשכון", "אבדו", "מעותיך"]
def context44ap1 : List String := ["מאי", "טעמיה", "דרבי", "אליעזר", "אלא", "לאו", "בדלא", "שוי", "שיעור", "זוזי", "ובדשמואל", "קא", "מיפלגי"]
def context44ap2 : List String := ["לא", "בדלא", "שוי", "כ\"ע", "לית", "להו", "דשמואל", "והכא", "בדשוי", "שיעור", "זוזי", "ובדרבי", "יצחק", "קא", "מיפלגי", "דאמר", "רבי", "יצחק", "מנין", "לבעל", "חוב", "שקונה", "משכון", "שנאמר", "(דברים", "כד,", "יג)", "ולך", "תהיה", "צדקה"]
def outstanding (wholeRisk : Bool) (debt value : Nat) :=
  if wholeRisk then 0 else debt - value
def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context43bp9.drop 13).take 3 = ["דברי", "רבי", "אליעזר"]) else
  if p = «rabbi-akiva» then decide ((context43bp9.drop 16).take 3 = ["רבי", "עקיבא", "אומר"]) else
  if p = «shmuel-(amora)» then decide ((context44ap1.drop 10).take 3 = ["ובדשמואל", "קא", "מיפלגי"]) else
  if p = «rabbi-yitzhak» then decide ((context44ap2.drop 11).take 4 = ["ובדרבי", "יצחק", "קא", "מיפלגי"]) else
  false

theorem textualCase (d v : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 6 = ["היכי", "דמי", "אי", "דשוי", "שיעור", "זוזי"]) ∧
    (((context44ap1.drop 4).take 6 = ["אלא", "לאו", "בדלא", "שוי", "שיעור", "זוזי"]) ∧ (outstanding true d v ≠ outstanding false d v ↔ v < d)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [outstanding]
  <;> omega

theorem consequence (d v : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 2).take 4 = ["אי", "דשוי", "שיעור", "זוזי"]) ∧
    (((context44ap2.drop 0).take 11 = ["לא", "בדלא", "שוי", "כ\"ע", "לית", "להו", "דשמואל", "והכא", "בדשוי", "שיעור", "זוזי"]) ∧ (d = v → (d ≠ outstanding false d v ↔ 0 < d))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [outstanding]
  <;> omega

end Talmud.TestingTheValueOfCollateral
