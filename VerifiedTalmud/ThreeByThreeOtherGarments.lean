import VerifiedTalmud.Catalog
/-! 26b:6. Take both sides as three of the same unit. A true flag selects the teacher of the school of Rabbi Yishmael. -/
namespace Talmud.ThreeByThreeOtherGarments
open Catalog

def words : List String := ["ולרבא", "דאמר", "שלשה", "על", "שלשה", "בשאר", "בגדים", "איכא", "בינייהו", "לרשב\"א", "אית", "ליה", "לתנא", "דבי", "רבי", "ישמעאל", "לית", "ליה", "שלשה", "על", "שלשה", "בשאר", "בגדים"]

abbrev accepts (ishmaelSchool : Bool) := !ishmaelSchool

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["ולרבא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 15).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (s : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 2).take 5 = ["שלשה", "על", "שלשה", "בשאר", "בגדים"]) ∧
    (s = 3 → 3 * s = 9) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 16).take 7 = ["לית", "ליה", "שלשה", "על", "שלשה", "בשאר", "בגדים"]) ∧
    (accepts a ≠ accepts b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ThreeByThreeOtherGarments
