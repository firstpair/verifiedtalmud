import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 30a:11. The first flag marks a storeroom, the second following Rabbi Shimon; one may begin taking from it. The mishna follows Rabbi Shimon (taken as shimon-bar-yochai), who rejects muktze; under him nothing is muktze whatever was designated. -/
namespace Talmud.BeginWithTheStoreroom
open Catalog

def words : List String := ["ומתחילין", "בערמת", "התבן:", "אמר", "רב", "כהנא", "זאת", "אומרת", "מתחילין", "באוצר", "תחלה", "מני", "ר'", "שמעון", "היא", "דלית", "ליה", "מוקצה"]

abbrev mayStart (storeroom followsRShimon : Bool) : Bool := storeroom && followsRShimon
abbrev muktzeApplies (followsRShimon designated : Bool) : Bool := !followsRShimon && !designated

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 13).take 1 = ["שמעון"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((words.drop 4).take 2 = ["רב", "כהנא"]) else
  false

theorem textualCase (r : Bool) :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    ((inPassage «shimon-bar-yochai» = true ∧
     (words.drop 8).take 3 = ["מתחילין", "באוצר", "תחלה"]) ∧
    (mayStart true r = r)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (d : Bool) :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    ((inPassage «shimon-bar-yochai» = true ∧
     (words.drop 15).take 3 = ["דלית", "ליה", "מוקצה"]) ∧
    (muktzeApplies true d = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.BeginWithTheStoreroom
