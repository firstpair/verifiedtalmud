import VerifiedTalmud.Catalog
/-! 37a:9. A true flag marks walking at the teacher’s right. Count the High Priest with the deputy at his right and the head of the family at his left. -/
namespace Talmud.WalkingBesideTeacher
open Catalog

def words : List String := ["הסגן", "בימינו", "וראש", "בית", "אב", "בשמאלו", "אמר", "רב", "יהודה", "המהלך", "לימין", "רבו", "הרי", "זה", "בור", "תנן", "הסגן", "בימינו", "וראש", "בית", "אב", "בשמאלו"]

abbrev boor (atRight : Bool) := atRight

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 8).take 1 = ["יהודה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 9).take 6 = ["המהלך", "לימין", "רבו", "הרי", "זה", "בור"]) ∧
    (boor r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (mid right left : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 0).take 6 = ["הסגן", "בימינו", "וראש", "בית", "אב", "בשמאלו"]) ∧
    (mid = 1 → right = 1 → left = 1 → left + mid + right = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.WalkingBesideTeacher
