import VerifiedTalmud.Catalog
/-! 3a:18. Asked. Joshua at Jericho. -/
namespace Talmud.JoshuaAtJericho
open Catalog

def words : List String := ["ועבודה", "חמורה", "מתלמוד", "תורה", "והכתיב", "(יהושע", "ה,", "יג)", "ויהי", "בהיות", "יהושע", "ביריחו", "וישא", "עיניו", "וירא", "והנה", "איש", "עומד", "לנגדו", "[וגו']", "וישתחו", "(לאפיו)"]

abbrev service4669 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «joshua» then decide ((words.drop 10).take 1 = ["יהושע"]) else
  false

theorem textualCase  :
    (inPassage «joshua» = true ∧
     (words.drop 0).take 4 = ["ועבודה", "חמורה", "מתלמוד", "תורה"]) ∧
    (service4669 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «joshua» = true ∧
     (words.drop 8).take 4 = ["ויהי", "בהיות", "יהושע", "ביריחו"]) ∧
    (service4669 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JoshuaAtJericho
