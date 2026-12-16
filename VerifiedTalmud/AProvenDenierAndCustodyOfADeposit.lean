import VerifiedTalmud.Catalog
/-! 14a:16. Model only the presumption invoked by the sender. With no established denial it applies when the custodian changes. If the original custodian is a proven denier the owner need not prefer leaving the deposit with him. No general rule for every new custodian is inferred. -/
namespace Talmud.AProvenDenierAndCustodyOfADeposit
open Catalog

def words : List String := ["פקדון", "לימא", "ליה", "אין", "רצונו", "שיהא", "פקדונו", "ביד", "אחר", "א\"ר", "זירא", "כשהוחזק", "כפרן"]

abbrev objection169 (other denier : Bool) := other && !denier

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 10).take 1 = ["זירא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 3).take 6 = ["אין", "רצונו", "שיהא", "פקדונו", "ביד", "אחר"]) ∧
    (objection169 o false = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o d : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 9).take 4 = ["א\"ר", "זירא", "כשהוחזק", "כפרן"]) ∧
    (objection169 o false ≠ objection169 o d ↔ o = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases d <;> decide

end Talmud.AProvenDenierAndCustodyOfADeposit
