import VerifiedTalmud.Catalog
/-! 19b:12. The flags mark Rabbi Meir’s view and that the condition contradicts the Torah. ר"מ is Rabbi Meir. He upholds the condition; on the Sages’ rule a condition against the Torah is void. The flags mark the stipulation not to designate and the Sages’ view. The Sages let him designate her, since he stipulated against what is written in the Torah. -/
namespace Talmud.SaleWithoutDesignation
open Catalog

def words : List String := ["תניא", "אידך", "המוכר", "את", "בתו", "ופסק", "על", "מנת", "שלא", "לייעד", "נתקיים", "התנאי", "דברי", "ר\"מ", "וחכ\"א", "אם", "רצה", "לייעד", "מייעד", "מפני", "שהתנה", "על", "מה", "שכתוב", "בתורה", "וכל", "המתנה", "על", "מה", "שכתוב", "בתורה", "תנאו", "בטל"]

abbrev conditionHolds (meirView againstTorah : Bool) : Bool := meirView || !againstTorah
abbrev mayDesignate (stipulatedNot sagesView : Bool) : Bool := !stipulatedNot || sagesView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 10).take 4 = ["נתקיים", "התנאי", "דברי", "ר\"מ"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 10).take 2 = ["נתקיים", "התנאי"]) ∧
    (conditionHolds true a = true ∧ conditionHolds false true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 15).take 4 = ["אם", "רצה", "לייעד", "מייעד"]) ∧
    (mayDesignate true true = true ∧ mayDesignate true false = false ∧ mayDesignate false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SaleWithoutDesignation
