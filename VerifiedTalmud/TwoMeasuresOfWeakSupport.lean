import VerifiedTalmud.Catalog
/-! 105b:1–2. For a tree the school of Yannai asks whether the trunk could yield a quarter kav vessel. For a branch Resh Lakish asks whether the hand encloses it. Compare the two tests on their respective objects. Keep trunk capacity fixed. The hand test enters only the branch classification. -/
namespace Talmud.TwoMeasuresOfWeakSupport
open Catalog

def paragraph1 : List String := ["עלו", "באילן", "שכוחו", "רע", "ובסוכה", "שכוחה", "רע", "טמא"]
def paragraph2 : List String := ["היכי", "דמי", "אילן", "שכוחו", "רע", "אמרי", "דבי", "ר'", "ינאי", "כל", "שאין", "בעיקרו", "לחוק", "רובע", "היכי", "דמי", "סוכה", "שכוחה", "רע", "אמר", "ר\"ל", "כל", "שנחבאת", "בחזיונה"]

def words : List String := paragraph1 ++ paragraph2
abbrev weak109 (branch quarter fitsHand : Bool) := if branch then fitsHand else !quarter

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 15).take 2 = ["ר'", "ינאי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 28).take 1 = ["ר\"ל"]) else
  false

theorem textualCase (q h : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 13).take 9 = ["אמרי", "דבי", "ר'", "ינאי", "כל", "שאין", "בעיקרו", "לחוק", "רובע"] ∧
     (words.drop 27).take 5 = ["אמר", "ר\"ל", "כל", "שנחבאת", "בחזיונה"]) ∧
    (weak109 false q h = weak109 true q h ↔ q ≠ h) := by
  refine ⟨by decide, ?_⟩
  cases q <;> cases h <;> decide

theorem consequence (b q : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 10).take 3 = ["אילן", "שכוחו", "רע"] ∧
     (words.drop 24).take 3 = ["סוכה", "שכוחה", "רע"] ∧
     (words.drop 29).take 3 = ["כל", "שנחבאת", "בחזיונה"]) ∧
    (weak109 b q true ≠ weak109 b q false ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases q <;> decide

end Talmud.TwoMeasuresOfWeakSupport
