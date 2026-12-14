import VerifiedTalmud.Catalog
/-! 142a:7. The first flag marks pure teruma at the bottom, the second fruit that is soiled when thrown. Without soiling the question would stand. The flags are as before. The case concerns fruits that are ruined when thrown, so they cannot be thrown off. Rabbi Elai (רבי אלעי), who reports Rav, is not named: the catalog has no entry with that spelling for an Amora. -/
namespace Talmud.SoiledFruitsCannotBeThrown
open Catalog

def words : List String := ["וכי", "טהורה", "למטה", "נמי", "לישדינהו", "ולינקטינהו", "אמר", "רבי", "אלעי", "אמר", "רב", "בפירות", "המיטנפין", "עסקינן"]

abbrev mayThrowImpure (pureBelow soilsWhenThrown : Bool) := pureBelow && !soilsWhenThrown

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 9).take 3 = ["אמר", "רב", "בפירות"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 0).take 6 = ["וכי", "טהורה", "למטה", "נמי", "לישדינהו", "ולינקטינהו"]) ∧
    (mayThrowImpure true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 11).take 3 = ["בפירות", "המיטנפין", "עסקינן"]) ∧
    (mayThrowImpure p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.SoiledFruitsCannotBeThrown
