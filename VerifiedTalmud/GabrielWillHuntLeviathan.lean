import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 74b:13. The first flag marks that the teacher came from Eretz Yisrael, the second that he cites Rabbi Yonatan. Rav Dimi came and reported it in Rabbi Yonatan’s name. Rabbi Yonatan is the Amora here; the catalog entry rabbi-yonatan covers both the Tanna and the Amora. The flag marks the future. Gabriel will in the future perform the act the next paragraph describes (the hunt of Leviathan); no one else in this teaching is assigned it. -/
namespace Talmud.GabrielWillHuntLeviathan
open Catalog

def words : List String := ["כי", "אתא", "רב", "דימי", "א\"ר", "יונתן", "עתיד", "גבריאל", "לעשות"]

abbrev reported (cameDown fromYonatan : Bool) : Bool := cameDown && fromYonatan
abbrev futureAct (who : Person) (future : Bool) : Bool := decide (who = «gabriel») && future

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 2).take 2 = ["רב", "דימי"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 5).take 1 = ["יונתן"]) else
  if p = «gabriel» then decide ((words.drop 7).take 1 = ["גבריאל"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «gabriel» = true ∧
     (words.drop 0).take 4 = ["כי", "אתא", "רב", "דימי"]) ∧
    (reported true y = y ∧ reported false y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «gabriel» = true ∧
     (words.drop 6).take 3 = ["עתיד", "גבריאל", "לעשות"]) ∧
    (futureAct «gabriel» f = f ∧ futureAct «rav-dimi» f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.GabrielWillHuntLeviathan
