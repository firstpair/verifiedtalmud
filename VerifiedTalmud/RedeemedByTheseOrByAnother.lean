import VerifiedTalmud.Catalog
/-! 15b:6. He reads the verse as speaking of redemption by someone other than the relatives. The opposing reading is attributed by abbreviation and is not linked. -/
namespace Talmud.RedeemedByTheseOrByAnother
open Catalog

def words : List String := ["מאי", "טעמא", "דרבי", "יוסי", "הגלילי", "אמר", "קרא", "אם", "לא", "יגאל", "באלה", "אלא", "באחר", "ויצא", "בשנת", "היובל", "ור\"ע", "אומר", "אם", "לא", "יגאל", "אלא", "באלה", "ויצא", "בשנת", "היובל", "ור'", "יוסי", "הגלילי", "מידי", "אלא", "באלה", "כתיב"]

abbrev servesUntilJubilee (yoseView redeemedByRelatives : Bool) := if yoseView then !redeemedByRelatives else redeemedByRelatives

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 3).take 2 = ["יוסי", "הגלילי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 7).take 9 = ["אם", "לא", "יגאל", "באלה", "אלא", "באחר", "ויצא", "בשנת", "היובל"]) ∧
    (servesUntilJubilee true r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 18).take 8 = ["אם", "לא", "יגאל", "אלא", "באלה", "ויצא", "בשנת", "היובל"]) ∧
    (servesUntilJubilee true r ≠ servesUntilJubilee false r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RedeemedByTheseOrByAnother
