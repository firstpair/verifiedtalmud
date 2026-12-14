import VerifiedTalmud.Catalog
/-! 62a:9. The first flag marks offering as a dove rather than a young pigeon, the second that the bird is a tasil. Raḥava’s source, Rabbi Yehuda, is left unnamed because the Hebrew title does not settle whether Rav Yehuda is meant. They are fit as doves and unfit as young pigeons. Rav Daniel bar Rav Ketina’s objection follows. -/
namespace Talmud.TasilAndRahavasDoves
open Catalog

def words : List String := ["אמר", "רחבה", "אמר", "רבי", "יהודה", "תסיל", "פסול", "משום", "תורין", "וכשר", "משום", "בני", "יונה", "דאציפי", "ותורין", "של", "רחבה", "כשרין", "משום", "תורין", "ופסולין", "משום", "בני", "יונה", "מתיב", "רב", "דניאל", "בר", "רב", "קטינא", "כל", "העופות"]

abbrev fitFor (asDove isTasil : Bool) : Bool := if isTasil then !asDove else asDove

def inPassage (p : Person) : Bool :=
  if p = «rahava» then decide ((words.drop 1).take 1 = ["רחבה"]) else
  if p = «rebbi-daniel-b-rav-qatina» then decide ((words.drop 26).take 4 = ["דניאל", "בר", "רב", "קטינא"]) else
  false

theorem textualCase  :
    (inPassage «rahava» = true ∧
     inPassage «rebbi-daniel-b-rav-qatina» = true ∧
     (words.drop 5).take 8 = ["תסיל", "פסול", "משום", "תורין", "וכשר", "משום", "בני", "יונה"]) ∧
    (fitFor true true = false ∧ fitFor false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rahava» = true ∧
     inPassage «rebbi-daniel-b-rav-qatina» = true ∧
     (words.drop 14).take 6 = ["ותורין", "של", "רחבה", "כשרין", "משום", "תורין"]) ∧
    (fitFor true false = true ∧ fitFor false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TasilAndRahavasDoves
