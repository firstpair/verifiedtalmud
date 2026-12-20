import VerifiedTalmud.Catalog
import VerifiedTalmud.SeparateWarrantsAndBedding
/-! 44b:9, 44b:10, 44b:11–12. Treat this as a historical classification of age. Compare the school of Rabbi Yannai’s and Rabbi Yoḥanan’s explanations of the dispute over Rabbi Meir’s shorter formulation, before the challenge from another teaching. Assume two completed years. Apply the earlier distinction about bedding to this clause, conditional on its ritual premises. Test the four target classes without extending that distinction to the other legal clauses. Separate the relationship classification and the adult’s potential liability from the child’s exemption in the text. These historical distinctions imply no capacity for consent. -/
namespace Talmud.TheAgeBoundaryAndSeparateConsequences
open Catalog

def paragraph9 : List String := ["מתני׳", "בת", "שלש", "שנים", "ויום", "אחד", "מתקדשת", "בביאה", "ואם", "בא", "עליה", "יבם", "קנאה", "וחייבין", "עליה", "משום", "אשת", "איש"]
def paragraph10 : List String := ["ומטמאה", "את", "בועלה", "לטמא", "משכב", "תחתון", "כעליון"]
def paragraph11 : List String := ["נשאת", "לכהן", "תאכל", "בתרומה", "בא", "עליה", "אחד", "מן", "הפסולין", "פסלה", "מן", "הכהונה", "בא", "עליה", "אחד", "מכל", "העריות", "האמורות", "בתורה", "מומתין", "עליה", "והיא", "פטורה"]
def paragraph12 : List String := ["פחות", "מכן", "כנותן", "אצבע", "בעין"]
def context44bp13 : List String := ["גמ׳", "ת\"ר", "בת", "ג'", "שנים", "מתקדשת", "בביאה", "דברי", "רבי", "מאיר", "וחכ\"א", "בת", "ג'", "שנים", "ויום", "אחד", "מאי", "בינייהו", "אמרי", "דבי", "רבי", "ינאי", "ערב", "ראש", "השנה", "איכא", "בינייהו"]
def context44bp14 : List String := ["ור'", "יוחנן", "אמר", "ל'", "יום", "בשנה", "חשובין", "שנה", "איכא", "בינייהו"]
def context44bp15 : List String := ["מיתיבי", "בת", "ג'", "שנים", "ואפי'", "בת", "שתי", "שנים", "ויום", "אחד", "מתקדשת", "בביאה", "דברי", "רבי", "מאיר", "וחכמים", "אומרים", "בת", "שלשה", "שנים", "ויום", "אחד"]
def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12

open SeparateWarrantsAndBedding
def counted (years daysNeeded daysInYear : Nat) : Prop :=
  3 ≤ years ∨ (years = 2 ∧ daysNeeded ≤ daysInYear)
def outcomes (threshold relationship prohibited : Bool) :=
  (threshold && relationship, threshold && prohibited, false)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((context44bp13.drop 8).take 2 = ["רבי", "מאיר"]) else
  if p = «rabbi-yannai» then decide ((context44bp13.drop 19).take 3 = ["דבי", "רבי", "ינאי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context44bp14.drop 1).take 2 = ["יוחנן", "אמר"]) else
  false

theorem differentCounts (d : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context44bp15.drop 5).take 5 = ["בת", "שתי", "שנים", "ויום", "אחד"] ∧
     (words.drop 0).take 6 = ["מתני׳", "בת", "שלש", "שנים", "ויום", "אחד"]) ∧
    ((counted 2 1 d ∧ ¬ counted 2 30 d) ↔ 1 ≤ d ∧ d ≤ 29) := by
  refine ⟨by decide, ?_⟩
  unfold counted
  omega

theorem bedding (t : Target) :
    ((words.drop 21).take 4 = ["לטמא", "משכב", "תחתון", "כעליון"]) ∧
    (passes t = true ↔ t = .food ∨ t = .drink) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem exemption (t r p : Bool) :
    ((words.drop 44).take 4 = ["מומתין", "עליה", "והיא", "פטורה"] ∧
     (words.drop 48).take 2 = ["פחות", "מכן"]) ∧
    ((outcomes t r p).2.2 = false ∧ ((outcomes t r p).2.1 = true ↔ t = true ∧ p = true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases r <;> cases p <;> decide

end Talmud.TheAgeBoundaryAndSeparateConsequences
