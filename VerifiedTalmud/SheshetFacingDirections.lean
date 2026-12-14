import VerifiedTalmud.Catalog
/-! 25a:10. Count four directions and remove the one Rav Sheshet excludes. A true flag denotes the east. The stated reason concerns the practice of heretics, not the absence of the divine presence. -/
namespace Talmud.SheshetFacingDirections
open Catalog

def words : List String := ["ואף", "רב", "ששת", "סבר", "שכינה", "בכל", "מקום", "דא\"ל", "רב", "ששת", "לשמעיה", "לכל", "רוחתא", "אוקמן", "לבר", "ממזרח", "ולאו", "משום", "דלית", "ביה", "שכינה", "אלא", "משום", "דמורו", "בה", "מיני"]

abbrev allowed (east : Bool) := !east

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 2).take 1 = ["ששת"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 11).take 5 = ["לכל", "רוחתא", "אוקמן", "לבר", "ממזרח"]) ∧
    (n = 4 → n - 1 = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (e : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 16).take 10 = ["ולאו", "משום", "דלית", "ביה", "שכינה", "אלא", "משום", "דמורו", "בה", "מיני"]) ∧
    (allowed e = false ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.SheshetFacingDirections
