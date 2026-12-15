import VerifiedTalmud.Catalog
/-! 75b:9. The first flag marks a father that is a ben pekua, the second a mother that is one. If paternity counts, an offspring of a ben pekua and a full animal both requires slaughter and is excluded from it, so it has no remedy. He speaks on the view that the father’s line counts; when both parents are full animals ordinary slaughter permits the offspring. -/
namespace Talmud.PekuaSireOnFullAnimal
open Catalog

def words : List String := ["אמר", "רב", "משרשיא", "לדברי", "האומר", "חוששין", "לזרע", "האב", "בן", "פקועה", "הבא", "על", "בהמה", "מעלייתא", "הולד", "אין", "לו", "תקנה"]

abbrev hasRemedy (fatherPekua motherPekua : Bool) : Bool := fatherPekua == motherPekua

def inPassage (p : Person) : Bool :=
  if p = «rav-mesharshiya» then decide ((words.drop 0).take 3 = ["אמר", "רב", "משרשיא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-mesharshiya» = true ∧
     (words.drop 8).take 10 = ["בן", "פקועה", "הבא", "על", "בהמה", "מעלייתא", "הולד", "אין", "לו", "תקנה"]) ∧
    (hasRemedy true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rav-mesharshiya» = true ∧
     (words.drop 3).take 5 = ["לדברי", "האומר", "חוששין", "לזרע", "האב"]) ∧
    (hasRemedy false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PekuaSireOnFullAnimal
