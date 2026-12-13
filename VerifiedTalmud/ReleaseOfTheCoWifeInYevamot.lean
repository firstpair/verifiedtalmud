import VerifiedTalmud.Catalog
/-! 87b:13. In Rabbi Shimon’s case involving the first husband’s brother, the co-wife remains bound under these alternatives only when neither levirate union nor ḥalitzah occurs. Of the two specified routes, the effect of adding ḥalitzah depends on whether union has already supplied a ground for exemption. -/
namespace Talmud.ReleaseOfTheCoWifeInYevamot
open Catalog

def words : List String := ["ר'", "יוסי", "אומר", "כתובתה", "על", "נכסי", "בעלה", "הראשון", "רבי", "אלעזר", "אומר", "הראשון", "זכאי", "במציאתה", "ובמעשה", "ידיה", "ובהפרת", "נדריה", "רבי", "שמעון", "אומר", "ביאתה", "או", "חליצתה", "מאחיו", "של", "ראשון", "פוטרת", "צרתה", "ואין", "הולד", "ממנו", "ממזר"]

def released (union removal : Bool) := union || removal

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 18).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase (u r : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 21).take 8 = ["ביאתה", "או", "חליצתה", "מאחיו", "של", "ראשון", "פוטרת", "צרתה"]) ∧
    (released u r = false ↔ u = false ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases r <;> decide

theorem consequence (u : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 23).take 6 = ["חליצתה", "מאחיו", "של", "ראשון", "פוטרת", "צרתה"]) ∧
    (released u true ≠ released u false ↔ u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.ReleaseOfTheCoWifeInYevamot
