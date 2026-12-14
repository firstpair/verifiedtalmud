import VerifiedTalmud.Catalog
/-! 50a:13. The flags say the earth was designated for use, that an act was done to prepare it, and that Rabban Shimon ben Gamliel’s view is followed. He holds that designation alone suffices. He is taken to be Rabban Shimon ben Gamliel of Usha. The Rabbis require an act; on their view designation without an act does not permit it, while an act permits it on either view. -/
namespace Talmud.DesignatingEarthForShabbatUse
open Catalog

def words : List String := ["אמרו", "רבנן", "קמיה", "דרב", "פפא", "כמאן", "כרבן", "שמעון", "בן", "גמליאל", "דאי", "כרבנן", "האמרי", "בעינן", "מעשה"]

abbrev usable (designated acted rsbgView : Bool) : Bool := acted || (designated && rsbgView)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 3 = ["קמיה", "דרב", "פפא"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 6).take 4 = ["כרבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 5).take 5 = ["כמאן", "כרבן", "שמעון", "בן", "גמליאל"]) ∧
    (usable true false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d r : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 10).take 5 = ["דאי", "כרבנן", "האמרי", "בעינן", "מעשה"]) ∧
    (usable true false false = false ∧ usable d true r = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases r <;> decide

end Talmud.DesignatingEarthForShabbatUse
