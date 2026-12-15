import VerifiedTalmud.Catalog
/-! 45a:16–17. Whether intercourse within her first three years disqualified her from marrying a priest; he said she is fit. The flags mark the age and her consent. ר"ע is Rabbi Akiva. She compared herself to a child who comes to enjoy honey; since she consented, she is unfit. -/
namespace Talmud.WithinThreeYearsAndTheParable
open Catalog

def paragraph16 : List String := ["ת\"ר", "מעשה", "באשה", "אחת", "שבאת", "לפני", "ר\"ע", "אמרה", "לו", "ר'", "נבעלתי", "בתוך", "שלש", "שנים", "מה", "אני", "לכהונה", "אמר", "לה", "כשרה", "את", "לכהונה"]
def paragraph17 : List String := ["אמרה", "לו", "רבי", "אמשול", "לך", "משל", "למה", "הדבר", "דומה", "לתינוק", "שטמנו", "לו", "אצבעו", "בדבש", "פעם", "ראשונה", "ושניה", "גוער", "בה", "שלישית", "מצצה", "אמר", "לה", "אם", "כן", "פסולה", "את", "לכהונה"]

def words : List String := paragraph16 ++ paragraph17
abbrev fitForPriest (underThree consented : Bool) : Bool := underThree && !consented

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 5).take 2 = ["לפני", "ר\"ע"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 10).take 4 = ["נבעלתי", "בתוך", "שלש", "שנים"]) ∧
    (fitForPriest true false = true ∧ fitForPriest false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (u : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 45).take 5 = ["אם", "כן", "פסולה", "את", "לכהונה"]) ∧
    (fitForPriest u true = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.WithinThreeYearsAndTheParable
