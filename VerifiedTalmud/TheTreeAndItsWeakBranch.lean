import VerifiedTalmud.Catalog
/-! 105a:16. The formula alone introduces a baraita. Its continuation treats a shared unstable tree or branch as enabling movement between the two people. Model only this route to impurity, with trunk weakness tested by capacity. The school of Rabbi Yannai asks whether a quarter-kav vessel can be hollowed out of the trunk. Reish Lakish asks if the branch fits within a fist. Treated as separate observations, the two weakness tests can disagree. -/
namespace Talmud.TheTreeAndItsWeakBranch
open Catalog

def words : List String := ["תנו", "רבנן"]
def context105bp2 : List String := ["היכי", "דמי", "אילן", "שכוחו", "רע", "אמרי", "דבי", "ר'", "ינאי", "כל", "שאין", "בעיקרו", "לחוק", "רובע", "היכי", "דמי", "סוכה", "שכוחה", "רע", "אמר", "ר\"ל", "כל", "שנחבאת", "בחזיונה"]
def context105bp1 : List String := ["עלו", "באילן", "שכוחו", "רע", "ובסוכה", "שכוחה", "רע", "טמא"]


def weak (trunk canHollow fitsHand : Bool) := if trunk then !canHollow else fitsHand
def exposure (shared weakSupport : Bool) := shared && weakSupport

def inPassage (p : Person) : Bool :=
  if p = «the-house-of-rebbi-yanna» then decide ((context105bp2.drop 6).take 3 = ["דבי", "ר'", "ינאי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context105bp2.drop 19).take 2 = ["אמר", "ר\"ל"]) else
  false

theorem baraita (together capacity hand : Bool) :
    ((context105bp1.drop 0).take 8 = ["עלו", "באילן", "שכוחו", "רע", "ובסוכה", "שכוחה", "רע", "טמא"] ∧
     (context105bp2.drop 9).take 5 = ["כל", "שאין", "בעיקרו", "לחוק", "רובע"] ∧
     (words.drop 0).take 2 = ["תנו", "רבנן"]) ∧
    (exposure together (weak true capacity hand) = true ↔ together = true ∧ capacity = false) := by
  refine ⟨by decide, ?_⟩
  cases together <;> cases capacity <;> cases hand <;> decide

theorem twoMeasures (hollow fist : Bool) :
    (inPassage «the-house-of-rebbi-yanna» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (context105bp1.drop 0).take 8 = ["עלו", "באילן", "שכוחו", "רע", "ובסוכה", "שכוחה", "רע", "טמא"] ∧
     (words.drop 0).take 2 = ["תנו", "רבנן"]) ∧
    (weak true hollow fist ≠ weak false hollow fist ↔ hollow = fist) := by
  refine ⟨by decide, ?_⟩
  cases hollow <;> cases fist <;> decide

end Talmud.TheTreeAndItsWeakBranch
