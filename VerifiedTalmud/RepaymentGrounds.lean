import VerifiedTalmud.Catalog
/-! 6b:9. Code direct benefit as zero and a precautionary decree as one. A true flag means paying them and a false flag collecting from them. Rava gives one ground for the whole clause, coded here as two. -/
namespace Talmud.RepaymentGrounds
open Catalog

def words : List String := ["לפורען", "ולפרוע", "מהן", "כו':", "בשלמא", "לפורען", "משום", "דקא", "מרווח", "להו", "אלא", "לפרוע", "מהן", "מעוטי", "ממעט", "להו", "אמר", "אביי", "גזירה", "לפרוע", "מהן", "אטו", "לפורען", "רבא", "אמר", "כולה", "משום", "דאזיל", "ומודה", "הוא"]

abbrev abayeGround (repaying : Bool) : Nat := if repaying then 0 else 1
abbrev ravaGround (_repaying : Bool) : Nat := 2

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 17).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 23).take 1 = ["רבא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 16).take 7 = ["אמר", "אביי", "גזירה", "לפרוע", "מהן", "אטו", "לפורען"]) ∧
    (abayeGround a = abayeGround b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 23).take 7 = ["רבא", "אמר", "כולה", "משום", "דאזיל", "ומודה", "הוא"]) ∧
    (ravaGround a = ravaGround b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RepaymentGrounds
