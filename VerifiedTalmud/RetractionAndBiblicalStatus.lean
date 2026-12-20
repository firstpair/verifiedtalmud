import VerifiedTalmud.Catalog
/-! 44a:5. On Reish Lakish’s reading of Rabbi Yosei, use the three-day allowance explained by Rabba as a response to deception. Assume no one has acquired the field. Compare the ordinance recognizing abandonment with the acquisition criterion assumed in the tithing objection. The former includes every acquisition. -/
namespace Talmud.RetractionAndBiblicalStatus
open Catalog

def words : List String := ["אבל", "דאורייתא", "לא", "הוי", "הפקר"]
def context44ap3 : List String := ["ר\"ל", "אמר", "מדסיפא", "ר'", "יוסי", "רישא", "נמי", "ר'", "יוסי", "ורישא", "היינו", "טעמא", "דלא", "לישתכח", "תורת", "הפקר"]
def context44ap4 : List String := ["אי", "הכי", "אפילו", "מיום", "הראשון", "נמי", "ליהוי", "הפקר", "אמר", "רבה", "מפני", "הרמאין", "דמפקירין", "והדרין", "בהון"]
def context44bp1 : List String := ["ודלמא", "אתי", "לעשורי", "מן", "החיוב", "על", "הפטור", "ומן", "הפטור", "על", "החיוב"]
def context43bp6 : List String := ["תניא", "המפקיר", "את", "שדהו", "כל", "שלשה", "ימים", "יכול", "לחזור", "בו", "מכאן", "ואילך", "אין", "יכול", "לחזור", "בו"]


def recognized (acquired : Bool) (days : Nat) := acquired || decide (3 ≤ days)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((context44ap3.drop 0).take 2 = ["ר\"ל", "אמר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context44ap3.drop 4).take 2 = ["יוסי", "רישא"]) else
  if p = «rabbah-b-nachmani» then decide ((context44ap4.drop 8).take 2 = ["אמר", "רבה"]) else
  false

theorem interval (d : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (context43bp6.drop 4).take 6 = ["כל", "שלשה", "ימים", "יכול", "לחזור", "בו"] ∧
     (words.drop 0).take 5 = ["אבל", "דאורייתא", "לא", "הוי", "הפקר"]) ∧
    (recognized false d = true ↔ d ≥ 3) := by
  refine ⟨by decide, ?_⟩
  simp [recognized]

theorem mismatch (a : Bool) (d : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (context44bp1.drop 3).take 4 = ["מן", "החיוב", "על", "הפטור"] ∧
     (words.drop 2).take 3 = ["לא", "הוי", "הפקר"]) ∧
    (recognized a d ≠ a ↔ a = false ∧ 3 ≤ d) := by
  refine ⟨by decide, ?_⟩
  cases a <;> simp [recognized]

end Talmud.RetractionAndBiblicalStatus
