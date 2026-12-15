import VerifiedTalmud.Catalog
/-! 96a:20. Fix all other conditions for valid annulment and restrict authority to personal action. Compare personal and delegated authority for an otherwise effective act. -/
namespace Talmud.StewardAndProspectiveAnnulment
open Catalog

def words : List String := ["שליח", "פלוגתא", "דר'", "יונתן", "ור'", "יאשיה", "דתניא", "האומר", "לאפוטרופוס", "כל", "נדרים", "שתהא", "אשתי", "נודרת", "מכאן", "עד", "שאבא", "ממקום", "פלוני", "הפר", "לה", "והפיר", "לה", "יכול", "יהו", "מופרין", "ת\"ל", "(במדבר", "ל,", "יד)", "אישה", "יקימנו", "ואישה", "יפרנו", "דברי", "ר'", "יאשיה", "ר'", "יונתן", "אומר", "מצינו", "בכל", "מקום", "ששלוחו", "של", "אדם", "כמותו"]

abbrev annul (general husband appointed : Bool) := husband || (general && appointed)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonatan» then decide ((words.drop 37).take 2 = ["ר'", "יונתן"]) else
  if p = «rabbi-yoshiah» then decide ((words.drop 35).take 2 = ["ר'", "יאשיה"]) else
  false

theorem textualCase (h a : Bool) :
    (inPassage «rabbi-yonatan» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     (words.drop 30).take 7 = ["אישה", "יקימנו", "ואישה", "יפרנו", "דברי", "ר'", "יאשיה"]) ∧
    (annul false h a = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases a <;> decide

theorem consequence (h a : Bool) :
    (inPassage «rabbi-yonatan» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     (words.drop 37).take 10 = ["ר'", "יונתן", "אומר", "מצינו", "בכל", "מקום", "ששלוחו", "של", "אדם", "כמותו"]) ∧
    (annul true h a ≠ annul false h a ↔ h = false ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases a <;> decide

end Talmud.StewardAndProspectiveAnnulment
