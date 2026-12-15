import VerifiedTalmud.Catalog
/-! 15a:8. Here, where he slaughtered unwittingly, his slaughter is fit. The flags mark unwitting action and Shabbat. Although one who slaughters intentionally on Shabbat is liable to death, the unwitting slaughterer’s act is fit. -/
namespace Talmud.UnwittingSlaughterOnShabbat
open Catalog

def words : List String := ["ומי", "מצית", "מוקמת", "לה", "בשוגג", "ורבי", "יהודה", "והא", "אף", "על", "פי", "שמתחייב", "בנפשו", "קתני", "הכי", "קאמר", "אע\"פ", "דבמזיד", "מתחייב", "בנפשו", "הוא", "הכא", "דבשוגג", "שחיטתו", "כשרה"]

abbrev valid (unwitting shabbat : Bool) : Bool := unwitting || !shabbat
abbrev deathLiable (intentional shabbat : Bool) : Bool := intentional && shabbat

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 5).take 2 = ["ורבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 21).take 4 = ["הכא", "דבשוגג", "שחיטתו", "כשרה"]) ∧
    (valid true true = true ∧ valid false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 18).take 3 = ["מתחייב", "בנפשו", "הוא"]) ∧
    (deathLiable true true = true ∧ deathLiable false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UnwittingSlaughterOnShabbat
