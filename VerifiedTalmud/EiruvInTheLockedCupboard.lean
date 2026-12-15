import VerifiedTalmud.Catalog
/-! 34b:13–14. The flags mark that the key was lost and that he knows where it is. Rabbi Eliezer invalidates the eiruv only when he does not know the key is in its place. ר״א is read as Rabbi Eliezer, as the English and the Mishna’s standard text have it. The flags mark that the person is in one place and that his eiruv is effectively in another, out of reach. Both together make the eiruv seem invalid, which the Gemara must resolve. -/
namespace Talmud.EiruvInTheLockedCupboard
open Catalog

def paragraph13 : List String := ["מתני׳", "נתנו", "במגדל", "ואבד", "המפתח", "הרי", "זה", "עירוב", "ר\"א", "אומר", "אם", "אינו", "יודע", "שהמפתח", "במקומו", "אינו", "עירוב:"]
def paragraph14 : List String := ["גמ׳", "ואמאי", "הוא", "במקום", "אחד", "ועירובו", "במקום", "אחר", "הוא"]

def words : List String := paragraph13 ++ paragraph14
abbrev validByEliezer (keyLost knowsKeyInPlace : Bool) : Bool := !keyLost || knowsKeyInPlace
abbrev separated (personHere eiruvElsewhere : Bool) : Bool := personHere && eiruvElsewhere

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 8).take 1 = ["ר\"א"]) else
  false

theorem textualCase (l k : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 10).take 6 = ["אם", "אינו", "יודע", "שהמפתח", "במקומו", "אינו"]) ∧
    (validByEliezer l k = false ↔ l = true ∧ k = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases k <;> decide

theorem consequence (p e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 19).take 7 = ["הוא", "במקום", "אחד", "ועירובו", "במקום", "אחר", "הוא"]) ∧
    (separated p e = true ↔ p = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases e <;> decide

end Talmud.EiruvInTheLockedCupboard
