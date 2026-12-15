import VerifiedTalmud.Catalog
/-! 32a:20–21. The flags mark Rabbi Shimon’s view and that the two verses are clearly assigned. Since he holds that they are not clearly assigned, loading too is done for free. Rabbi Shimon of the mishna is taken to be Rabbi Shimon bar Yoḥai. The flags mark “lying under its burden” and “fallen on the road”. The first speaks of unloading, while the second means animals and loads lying on the road, that is loading. -/
namespace Talmud.LoadingAndUnloadingVersesUndefined
open Catalog

def paragraph20 : List String := ["ורבי", "שמעון", "מאי", "טעמא", "משום", "דלא", "מסיימי", "קראי"]
def paragraph21 : List String := ["ורבנן", "אמאי", "לא", "מסיימי", "קראי", "הכא", "כתיב", "רובץ", "תחת", "משאו", "התם", "כתיב", "נופלין", "בדרך", "דרמו", "אינהו", "וטעונייהו", "באורחא", "משמע", "ורבי", "שמעון", "נופלין", "בדרך", "אינהו", "וטעונייהו", "עלוייהו", "משמע"]

def words : List String := paragraph20 ++ paragraph21
abbrev loadingForFree (shimonView versesDefined : Bool) : Bool := shimonView && !versesDefined
abbrev unloadingVerse (crouchingUnderLoad fallenOnRoad : Bool) : Bool := crouchingUnderLoad && !fallenOnRoad

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 2 = ["ורבי", "שמעון"]) else
  false

theorem textualCase (s d : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 4).take 4 = ["משום", "דלא", "מסיימי", "קראי"]) ∧
    (loadingForFree s d = true ↔ s = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

theorem consequence (c f : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 13).take 5 = ["הכא", "כתיב", "רובץ", "תחת", "משאו"]) ∧
    (unloadingVerse c f = true ↔ c = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases f <;> decide

end Talmud.LoadingAndUnloadingVersesUndefined
