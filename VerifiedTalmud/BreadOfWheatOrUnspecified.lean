import VerifiedTalmud.Catalog
/-! 26b:13–14. Breads are 0 wheat, 1 barley, 2 bread unspecified. Shmuel requires the lips to express what the heart decided; where the two agree he is bound. Rav Sheshet reads: if he decided on wheat bread and said barley bread he is not bound; if he decided on wheat and said plain bread he is. -/
namespace Talmud.BreadOfWheatOrUnspecified
open Catalog

def paragraph13 : List String := ["אלא", "לשמואל", "קשיא"]
def paragraph14 : List String := ["אמר", "רב", "ששת", "תריץ", "ואימא", "הכי", "בשפתים", "ולא", "שגמר", "בלבו", "להוציא", "פת", "חטין", "והוציא", "פת", "שעורין", "גמר", "בלבו", "להוציא", "פת", "חטין", "והוציא", "פת", "סתם", "מנין", "ת\"ל", "לכל", "אשר", "יבטא", "האדם"]

def words : List String := paragraph13 ++ paragraph14
abbrev bound (spoke thought : Nat) : Bool := spoke == thought || spoke == 2

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 2 = ["אלא", "לשמואל"]) else
  if p = «rav-sheshet» then decide ((words.drop 3).take 3 = ["אמר", "רב", "ששת"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 0).take 3 = ["אלא", "לשמואל", "קשיא"]) ∧
    (bound 0 0 = true ∧ bound 1 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 19).take 8 = ["גמר", "בלבו", "להוציא", "פת", "חטין", "והוציא", "פת", "סתם"]) ∧
    (bound 1 0 = false ∧ bound 2 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BreadOfWheatOrUnspecified
