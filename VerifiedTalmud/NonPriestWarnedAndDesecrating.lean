import VerifiedTalmud.Catalog
/-! 16a:4–5. The flags mark that a person is warned against the service and that he performed it. Both are warned, and if they serve they desecrate; so too a non-priest. The flags mark the verse “a stranger shall not come near you” and the death penalty verse alone. The warning comes from “a stranger shall not come near you”, not from the verse that states the punishment. -/
namespace Talmud.NonPriestWarnedAndDesecrating
open Catalog

def paragraph4 : List String := ["בעל", "מום", "יוכיח", "וחזר", "הדין", "לא", "ראי", "זה", "כראי", "זה", "ולא", "ראי", "זה", "כראי", "זה", "הצד", "השוה", "שבהן", "שמוזהרין", "ואם", "עבדו", "חיללו", "אף", "אני", "אביא", "זר", "שהוא", "מוזהר", "ואם", "עבד", "חילל"]
def paragraph5 : List String := ["מנלן", "דמוזהר", "אי", "מוינזרו", "חילול", "בגופיה", "כתיב", "ביה", "אלא", "(במדבר", "יח,", "ד)", "מוזר", "לא", "יקרב", "אליכם"]

def words : List String := paragraph4 ++ paragraph5
abbrev desecrates (warned performed : Bool) : Bool := warned && performed
abbrev warnedByVerse (strangerShallNotApproach deathVerseOnly : Bool) : Bool := strangerShallNotApproach && !deathVerseOnly

theorem textualCase (w p : Bool) :
    ((words.drop 15).take 7 = ["הצד", "השוה", "שבהן", "שמוזהרין", "ואם", "עבדו", "חיללו"]) ∧
    (desecrates w p = true ↔ w = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases p <;> decide

theorem consequence (s d : Bool) :
    ((words.drop 43).take 4 = ["מוזר", "לא", "יקרב", "אליכם"]) ∧
    (warnedByVerse s d = true ↔ s = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

end Talmud.NonPriestWarnedAndDesecrating
