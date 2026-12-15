import VerifiedTalmud.Catalog
/-! 22b:1. The proposed reading of the mishna requires one who builds a wall next to his neighbor’s wall to keep it four cubits away; the variable is the distance kept. The first flag marks that the mishna speaks of a wall that already stood, the second the reading that it concerns building a wall for the first time. Rava objects that the mishna’s words “one whose wall was near” describe an existing wall, so the new-wall reading does not fit. -/
namespace Talmud.NewWallFourCubitsAway
open Catalog

def words : List String := ["הבא", "לסמוך", "לא", "יסמוך", "אלא", "אם", "כן", "הרחיק", "ממנו", "ארבע", "אמות", "מתקיף", "לה", "רבא", "והא", "מי", "שהיה", "כותלו", "סמוך", "לכותל", "חבירו", "קתני"]

abbrev cubitsRequired : Nat := 4
abbrev mishnaFits (wallExisted newReading : Bool) : Bool := !newReading || !wallExisted

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 11).take 3 = ["מתקיף", "לה", "רבא"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 4).take 7 = ["אלא", "אם", "כן", "הרחיק", "ממנו", "ארבע", "אמות"]) ∧
    (d < cubitsRequired → d + 1 ≤ 4) := by
  refine ⟨by decide, ?_⟩
  unfold cubitsRequired
  omega

theorem consequence (e : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 14).take 8 = ["והא", "מי", "שהיה", "כותלו", "סמוך", "לכותל", "חבירו", "קתני"]) ∧
    (mishnaFits true true = false ∧ mishnaFits false true = true ∧ mishnaFits e false = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.NewWallFourCubitsAway
