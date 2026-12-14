import VerifiedTalmud.Catalog
/-! 82a:9–10. The number counts the permitted parts in the mixture. For a priest the item is permitted already; for an Israelite it never becomes permitted. Neither case is a later permission. -/
namespace Talmud.PermittedLaterNotNullified
open Catalog

def paragraph9 : List String := ["רב", "אשי", "אמר", "סיפא", "משום", "דהוי", "ליה", "דבר", "שיש", "לו", "מתירין", "וכל", "דבר", "שיש", "לו", "מתירין", "אפילו", "באלף", "לא", "בטיל"]
def paragraph10 : List String := ["והא", "דרב", "אשי", "בדותא", "היא", "למאן", "אי", "לכהן", "מישרא", "שרי", "אי", "לישראל", "לעולם", "אסור", "אלא", "הא", "דרב", "אשי", "בדותא", "היא"]

def words : List String := paragraph9 ++ paragraph10
abbrev nullified (hasPermitters : Bool) (parts : Nat) : Bool := !hasPermitters && decide (2 ≤ parts)
abbrev permittedLater (permittedNow everPermitted : Bool) := !permittedNow && everPermitted

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["רב", "אשי", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 11).take 9 = ["וכל", "דבר", "שיש", "לו", "מתירין", "אפילו", "באלף", "לא", "בטיל"]) ∧
    (nullified true 1000 = false ∧ nullified false 1000 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e n : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 26).take 8 = ["אי", "לכהן", "מישרא", "שרי", "אי", "לישראל", "לעולם", "אסור"]) ∧
    (permittedLater true e = false ∧ permittedLater n false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases n <;> decide

end Talmud.PermittedLaterNotNullified
