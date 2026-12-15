import VerifiedTalmud.Catalog
/-! 23b:13. The verse names the tunic and trousers, two garments; “shall he put on” adds the mitre and the belt, four in all. It is Rabbi Yehuda’s view (the Tanna, rabbi-yehudah-b-ilai); without the extra word only the two garments named would be worn. -/
namespace Talmud.YilbashAddsMitreAndBelt
open Catalog

def words : List String := ["נימא", "כתנאי", "על", "בשרו", "מה", "תלמוד", "לומר", "ילבש", "להביא", "מצנפת", "ואבנט", "להרמה", "דברי", "רבי", "יהודה"]

abbrev garments (base : Nat) (yilbash : Bool) : Nat := if yilbash then base + 2 else base
abbrev sage : Person := «rabbi-yehudah-b-ilai»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 13).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 4 = ["להביא", "מצנפת", "ואבנט", "להרמה"]) ∧
    (garments 2 true = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 2).take 6 = ["על", "בשרו", "מה", "תלמוד", "לומר", "ילבש"]) ∧
    (sage = «rabbi-yehudah-b-ilai» ∧ garments 2 false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YilbashAddsMitreAndBelt
