import VerifiedTalmud.Catalog
/-! 118a:5–6. Outside the wilderness both agree that libations accompanied the offerings; the first flag marks the wilderness, the second the first tanna’s view. Whether libations were offered in the wilderness: the first tanna says no, the Rabbis say yes. -/
namespace Talmud.LibationsInTheWilderness
open Catalog

def paragraph5 : List String := ["חכמים", "היינו", "תנא", "קמא"]
def paragraph6 : List String := ["אמר", "רב", "פפא", "קרבו", "נסכים", "במדבר", "איכא", "בינייהו:"]

def words : List String := paragraph5 ++ paragraph6
abbrev libationsOffered (inWilderness firstTannaView : Bool) := !(inWilderness && firstTannaView)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 6).take 1 = ["פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 4 = ["חכמים", "היינו", "תנא", "קמא"]) ∧
    (libationsOffered false true = true ∧ libationsOffered false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 7).take 5 = ["קרבו", "נסכים", "במדבר", "איכא", "בינייהו:"]) ∧
    (libationsOffered true true = false ∧ libationsOffered true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LibationsInTheWilderness
