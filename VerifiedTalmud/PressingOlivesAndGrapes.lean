import VerifiedTalmud.Catalog
/-! 145a:15. In Rav Ḥiyya bar Ashi’s report from Rav, other produce and operations other than pressing fall outside this stated scope of Torah liability. Inclusion alone does not suffice for guilt. The parallel teaching in the school of Menashe adds a case to an olive-only test precisely for pressing grapes without olives. -/
namespace Talmud.PressingOlivesAndGrapes
open Catalog

def words : List String := ["אמר", "רב", "חייא", "בר", "אשי", "אמר", "רב", "דבר", "תורה", "אינו", "חייב", "אלא", "על", "דריסת", "זיתים", "וענבים", "בלבד", "וכן", "תני", "דבי", "מנשה", "דבר", "תורה", "אינו", "חייב", "אלא", "על", "דריסת", "זיתים", "וענבים", "בלבד", "ואין", "עד", "מפי", "עד", "כשר"]

def withinScope (pressed olive grape : Bool) := pressed && (olive || grape)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 1 = ["רב"]) else
  if p = «rav-chiya-b-ashi» then decide ((words.drop 1).take 4 = ["רב", "חייא", "בר", "אשי"]) else
  false

theorem textualCase (p o g : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     (words.drop 9).take 8 = ["אינו", "חייב", "אלא", "על", "דריסת", "זיתים", "וענבים", "בלבד"]) ∧
    (withinScope p o g = false ↔ p = false ∨ (o = false ∧ g = false)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases o <;> cases g <;> decide

theorem consequence (p o g : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     (words.drop 17).take 14 = ["וכן", "תני", "דבי", "מנשה", "דבר", "תורה", "אינו", "חייב", "אלא", "על", "דריסת", "זיתים", "וענבים", "בלבד"]) ∧
    (withinScope p o g ≠ (p && o) ↔ p = true ∧ o = false ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases o <;> cases g <;> decide

end Talmud.PressingOlivesAndGrapes
