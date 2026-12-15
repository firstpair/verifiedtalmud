import VerifiedTalmud.Catalog
/-! 3a:9. View 1 is Rabbi Yehuda, view 0 Rabbi Meir. The flag says the tribe acted on its own tribal court’s ruling. Rabbi Yehuda makes that tribe liable. The Gemara identifies the Sages of the mishna with Rabbi Yehuda; Rabbi Meir (view 0) imposes no offering for a tribal court’s ruling. -/
namespace Talmud.TribeActingOnItsOwnCourt
open Catalog

def words : List String := ["ואיבעית", "אימא", "שבט", "שעשה", "בהוראת", "בית", "דינו", "ומאן", "חכמי'", "רבי", "יהודה", "היא", "דתניא", "שבט", "שעשה", "בהוראת", "בית", "דינו", "אותו", "השבט", "חייב"]

abbrev tribeBrings (view : Nat) (ownCourtRuling : Bool) : Bool := decide (view = 1) && ownCourtRuling

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 9).take 3 = ["רבי", "יהודה", "היא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 8 = ["שבט", "שעשה", "בהוראת", "בית", "דינו", "אותו", "השבט", "חייב"]) ∧
    (tribeBrings 1 r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 4 = ["רבי", "יהודה", "היא", "דתניא"]) ∧
    (tribeBrings 0 r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TribeActingOnItsOwnCourt
