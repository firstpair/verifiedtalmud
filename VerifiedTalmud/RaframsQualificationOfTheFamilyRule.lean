import VerifiedTalmud.Catalog
/-! 81b:14. The earlier family exception is subject to a further privacy condition. Embarrassment removes the allowance even if the earlier criteria hold. Hold all other conditions together in one flag. The new restriction changes only a case previously eligible in which embarrassment is present. -/
namespace Talmud.RaframsQualificationOfTheFamilyRule
open Catalog

def words : List String := ["אמר", "רפרם", "בר", "פפא", "א\"ר", "חסדא", "לא", "שנו", "אלא", "שאינה", "בושה", "לעמוד", "לפניו", "ערום", "אבל", "בושה", "לעמוד", "לפניו", "ערום", "אסור", "מאי", "טעמא", "יצר", "אלבשה"]

abbrev allowance176 (otherwiseEligible embarrassed : Bool) := otherwiseEligible && !embarrassed

def inPassage (p : Person) : Bool :=
  if p = «rafram-(i)» then decide ((words.drop 1).take 3 = ["רפרם", "בר", "פפא"]) else
  if p = «rav-chisda» then decide ((words.drop 5).take 1 = ["חסדא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rafram-(i)» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 0).take 11 = ["אמר", "רפרם", "בר", "פפא", "א\"ר", "חסדא", "לא", "שנו", "אלא", "שאינה", "בושה"]) ∧
    (allowance176 e true = false ∧ allowance176 e false = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e b : Bool) :
    (inPassage «rafram-(i)» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 14).take 6 = ["אבל", "בושה", "לעמוד", "לפניו", "ערום", "אסור"]) ∧
    (allowance176 e b ≠ e ↔ e = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases b <;> decide

end Talmud.RaframsQualificationOfTheFamilyRule
