import VerifiedTalmud.Catalog
/-! 105b:2. A true flag marks a judge who depends on gifts. The expositor, Rav Naḥman bar Kohen, has no catalog entry. The king and the priest of the exposition differ only in dependence. -/
namespace Talmud.JudgeLikeKingOrPriest
open Catalog

def words : List String := ["כי", "אתא", "רב", "דימי", "אמר", "דרש", "רב", "נחמן", "בר", "כהן", "מאי", "דכתיב", "(משלי", "כט,", "ד)", "מלך", "במשפט", "יעמיד", "ארץ", "ואיש", "תרומות", "יהרסנה", "אם", "דומה", "דיין", "למלך", "שאינו", "צריך", "לכלום", "יעמיד", "ארץ", "ואם", "דומה", "לכהן", "שמחזר", "על", "הגרנות", "יהרסנה"]

abbrev establishes (needy : Bool) := !needy

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 3).take 1 = ["דימי"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav-dimi» = true ∧
     (words.drop 22).take 9 = ["אם", "דומה", "דיין", "למלך", "שאינו", "צריך", "לכלום", "יעמיד", "ארץ"]) ∧
    (establishes n = true ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-dimi» = true ∧
     (words.drop 31).take 7 = ["ואם", "דומה", "לכהן", "שמחזר", "על", "הגרנות", "יהרסנה"]) ∧
    (establishes a ≠ establishes b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.JudgeLikeKingOrPriest
