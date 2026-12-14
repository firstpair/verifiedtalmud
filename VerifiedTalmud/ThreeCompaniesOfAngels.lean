import VerifiedTalmud.Catalog
/-! 104a:8. Three companies greet the righteous and three meet the wicked. Rabbi Elazar is taken as the amora. A true argument marks a righteous person. Ministering angels are coded true and angels of destruction false. -/
namespace Talmud.ThreeCompaniesOfAngels
open Catalog

def words : List String := ["אמר", "ר'", "אלעזר", "בשעה", "שהצדיק", "נפטר", "מן", "העולם", "שלש", "כיתות", "של", "מלאכי", "השרת", "יוצאות", "לקראתו", "אחת", "אומרת", "לו", "בא", "בשלום", "ואחת", "אומרת", "הולך", "נכחו", "ואחת", "אומרת", "לו", "יבא", "שלום", "ינוחו", "על", "משכבותם", "בשעה", "שהרשע", "נאבד", "מן", "העולם", "שלש", "כיתות", "של", "מלאכי", "חבלה", "יוצאות", "לקראתו", "אחת", "אומרת", "(ישעיהו", "מח,", "כב)", "אין", "שלום", "אמר", "ה'", "לרשעים", "ואחת", "אומרת", "לו", "(ישעיהו", "נ,", "יא)", "למעצבה", "ישכב", "ואחת", "אומרת", "לו", "(יחזקאל", "לב,", "יט)", "רדה", "והשכבה", "את", "ערלים:"]

abbrev escort (righteous : Bool) := righteous

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 1 = ["אלעזר"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 8).take 7 = ["שלש", "כיתות", "של", "מלאכי", "השרת", "יוצאות", "לקראתו"]) ∧
    (a = 3 → b = 3 → a + b = 6) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (r : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 32).take 12 = ["בשעה", "שהרשע", "נאבד", "מן", "העולם", "שלש", "כיתות", "של", "מלאכי", "חבלה", "יוצאות", "לקראתו"]) ∧
    (escort r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ThreeCompaniesOfAngels
