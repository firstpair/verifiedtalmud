import VerifiedTalmud.Catalog
/-! 127a:15. Fruits now, principal later. Honoring parents, kindness. -/
namespace Talmud.FruitsInThisWorld
open Catalog

def words : List String := ["איני", "והא", "אנן)", "תנן", "אלו", "דברים", "שאדם", "עושה", "אותם", "ואוכל", "פירותיהן", "בעולם", "הזה", "והקרן", "קיימת", "לו", "לעולם", "הבא", "ואלו", "הן", "כיבוד", "אב", "ואם", "וגמילות", "חסדים", "והבאת", "שלום", "שבין", "אדם", "לחברו", "ות\"ת", "כנגד", "כולם)", "[הני", "אין", "מידי", "אחרינא", "לא]"]

abbrev principal3667 : Bool := true

theorem textualCase  :
    ((words.drop 4).take 9 = ["אלו", "דברים", "שאדם", "עושה", "אותם", "ואוכל", "פירותיהן", "בעולם", "הזה"]) ∧
    (principal3667 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 5 = ["כיבוד", "אב", "ואם", "וגמילות", "חסדים"]) ∧
    (principal3667 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FruitsInThisWorld
