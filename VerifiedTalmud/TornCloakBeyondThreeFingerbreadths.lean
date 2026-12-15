import VerifiedTalmud.Catalog
/-! 41a:19. The flag says the tear is within three fingerbreadths of the edge; the number is the tear’s distance from the edge. Raḥava reports Rabbi Yehuda: beyond three one may sew. Within three fingerbreadths of the edge, where the fringes are placed, he may not sew. -/
namespace Talmud.TornCloakBeyondThreeFingerbreadths
open Catalog

def words : List String := ["אמר", "רחבה", "אמר", "ר'", "יהודה", "טלית", "שנקרעה", "חוץ", "לשלש", "יתפור", "תוך", "שלש", "לא", "יתפור"]

abbrev maySew (tornWithinThree : Bool) (fingerbreadths : Nat) : Bool := !tornWithinThree && fingerbreadths > 3

def inPassage (p : Person) : Bool :=
  if p = «rahava» then decide ((words.drop 1).take 1 = ["רחבה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rahava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 5 = ["טלית", "שנקרעה", "חוץ", "לשלש", "יתפור"]) ∧
    (maySew false 4 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rahava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 4 = ["תוך", "שלש", "לא", "יתפור"]) ∧
    (maySew true n = false) := by
  refine ⟨by decide, ?_⟩
  simp [maySew]

end Talmud.TornCloakBeyondThreeFingerbreadths
