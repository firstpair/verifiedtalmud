import VerifiedTalmud.Catalog
/-! 74b:1. Use elapsed days, with b the third birthday and b+1 the stated boundary. The class includes the birthday itself and excludes the following day. Restrict to the example in the gloss. The proposed reading includes even the early case among exclusions from priestly marriage, whereas Rabbi Shimon permits the early case. -/
namespace Talmud.TheYoungConvertAndThePriestlyReading
open Catalog

def words : List String := ["הכי", "קאמר", "כל", "האסורים", "לבא", "בקהל", "כהונה", "מאי", "נינהו", "גיורת", "פחותה", "מבת", "שלש", "שנים", "ויום", "אחד", "ודלא", "כר'", "שמעון", "בן", "יוחי", "מותרין", "לבוא", "זה", "בזה"]

abbrev early176 (conversion boundary : Nat) := conversion < boundary

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 18).take 3 = ["שמעון", "בן", "יוחי"]) else
  false

theorem textualCase (b : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 9).take 7 = ["גיורת", "פחותה", "מבת", "שלש", "שנים", "ויום", "אחד"]) ∧
    (early176 b (b+1) ∧ ¬ early176 (b+1) (b+1)) := by
  refine ⟨by decide, ?_⟩
  unfold early176
  omega

theorem consequence (c b : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 9).take 12 = ["גיורת", "פחותה", "מבת", "שלש", "שנים", "ויום", "אחד", "ודלא", "כר'", "שמעון", "בן", "יוחי"]) ∧
    (early176 c (b+1) ↔ c ≤ b) := by
  refine ⟨by decide, ?_⟩
  unfold early176
  omega

end Talmud.TheYoungConvertAndThePriestlyReading
