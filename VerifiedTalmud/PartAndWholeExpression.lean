import VerifiedTalmud.Catalog
/-! 64b:4. The quantifier distinction in the reading of “some of” as a proper nonempty part. Other legal conditions are excluded. -/
namespace Talmud.PartAndWholeExpression
open Catalog

def words : List String := ["אמר", "רב", "אחא", "בריה", "דרבא", "העביר", "כל", "זרעו", "פטור", "שנאמר", "מזרעך", "ולא", "כל", "זרעך"]

def part (n total : Nat) : Prop := 0 < n ∧ n < total

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rava» then decide ((words.drop 1).take 4 = ["רב", "אחא", "בריה", "דרבא"]) else
  false

theorem whole (n : Nat) :
    (inPassage «rav-aha-b-rava» = true ∧
     (words.drop 10).take 4 = ["מזרעך", "ולא", "כל", "זרעך"]) ∧
    (¬ part n n) := by
  refine ⟨by decide, ?_⟩
  simp [part]

theorem possible (t : Nat) :
    (inPassage «rav-aha-b-rava» = true ∧
     (words.drop 5).take 4 = ["העביר", "כל", "זרעו", "פטור"]) ∧
    ((∃ n, part n t) ↔ 2 ≤ t) := by
  refine ⟨by decide, ?_⟩
  unfold part
  constructor
  · rintro ⟨n, hn⟩; omega
  · intro h; exact ⟨1, by omega⟩

end Talmud.PartAndWholeExpression
