import VerifiedTalmud.Catalog
/-! 113a:4. The flags mark Rabbi Yehuda’s view, a knot and a bow. The first Tanna forbids a knot but allows a bow. The flags are as above. He allows wrapping a belt or sash around it, but not a bow. -/
namespace Talmud.BucketRopeKnotOrBow
open Catalog

def words : List String := ["ורמינהו", "חבל", "דלי", "שנפסק", "לא", "יהא", "קושרו", "אלא", "עונבו", "ורבי", "יהודה", "אומר", "כורך", "עליו", "פונדא", "או", "פסקיא", "ובלבד", "שלא", "יענבנו"]

abbrev allowedTie (yehudaView knot bow : Bool) := !knot && (!yehudaView || !bow)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 9).take 4 = ["ורבי", "יהודה", "אומר", "כורך"]) else
  false

theorem textualCase (y b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 5 = ["לא", "יהא", "קושרו", "אלא", "עונבו"]) ∧
    (allowedTie false false true = true ∧ allowedTie y true b = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases b <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 17).take 3 = ["ובלבד", "שלא", "יענבנו"]) ∧
    (allowedTie true false true = false ∧ allowedTie true false false = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.BucketRopeKnotOrBow
