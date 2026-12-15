import VerifiedTalmud.Catalog
/-! 78a:21. Hold all independent conditions for delivery fixed. Model the two features expressly combined in the positive clause. Under the analogy to a courtyard, independent guarding by the recipient is outside her control. -/
namespace Talmud.GuardingTheRecipientOfTheDocument
open Catalog

def words : List String := ["אמר", "רבא", "כתב", "לה", "גט", "ונתנו", "ביד", "עבדה", "ישן", "ומשמרתו", "ה\"ז", "גט", "ניעור", "אינו", "גט", "דהויא", "ליה", "חצר", "המשתמרת", "שלא", "לדעתה"]

abbrev validDelivery (sleeping guardedByHer : Bool) := sleeping && guardedByHer

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 12 = ["אמר", "רבא", "כתב", "לה", "גט", "ונתנו", "ביד", "עבדה", "ישן", "ומשמרתו", "ה\"ז", "גט"]) ∧
    (validDelivery true g = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 12).take 9 = ["ניעור", "אינו", "גט", "דהויא", "ליה", "חצר", "המשתמרת", "שלא", "לדעתה"]) ∧
    (validDelivery true g ≠ validDelivery false g ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.GuardingTheRecipientOfTheDocument
