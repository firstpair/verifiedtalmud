import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 104a:22. The flags mark that the widow demanded her marriage contract and that she did so within the twenty-five years of the mishna (104a:11). The continuation on 104b says she is then as at the start of her widowhood. The baraita, completed on 104b, gives her a fresh period from the demand; the period is the twenty-five years of the mishna at 104a:11. -/
namespace Talmud.BarKazaDemandRestartsTheClock
open Catalog

def words : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "תני", "רב", "יהודה", "בר", "קזא", "במתניתא", "דבי", "בר", "קזא", "תבעה", "כתובתה"]

abbrev restarts (demanded withinPeriod : Bool) : Bool := demanded && withinPeriod
abbrev deadline (demandYear period : Nat) : Nat := demandYear + period

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 2).take 3 = ["נחמן", "בר", "יצחק"]) else
  if p = «rav-yehuda-b-kaza» then decide ((words.drop 7).take 3 = ["יהודה", "בר", "קזא"]) else
  false

theorem textualCase (d w : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-yehuda-b-kaza» = true ∧
     (words.drop 14).take 2 = ["תבעה", "כתובתה"]) ∧
    (restarts d w = true ↔ d = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases w <;> decide

theorem consequence (d p : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-yehuda-b-kaza» = true ∧
     (words.drop 10).take 4 = ["במתניתא", "דבי", "בר", "קזא"]) ∧
    (p = 25 → deadline d p = d + 25) := by
  refine ⟨by decide, ?_⟩
  unfold deadline
  omega

end Talmud.BarKazaDemandRestartsTheClock
