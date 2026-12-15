import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 147b:17. One may not reset a fracture on Shabbat; on a weekday one may. The first flag is a fracture; the second Shabbat. Rav Ḥana of Baghdad reports it in the name of Shmuel; the Hebrew here gives him the title Rabbi, and he is taken to be the catalog's Rav Ḥana of Baghdad. -/
namespace Talmud.ResettingABoneOnShabbat
open Catalog

def words : List String := ["ואין", "מחזירין", "את", "השבר:", "אמר", "רבי", "חנא", "בגדתאה", "אמר", "שמואל"]

abbrev mayReset (fracture shabbat : Bool) : Bool := !(fracture && shabbat)
abbrev chain : List Person := [«rav-hana-of-baghdad», «shmuel-(amora)»]

def inPassage (p : Person) : Bool :=
  if p = «rav-hana-of-baghdad» then decide ((words.drop 6).take 2 = ["חנא", "בגדתאה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 9).take 1 = ["שמואל"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-hana-of-baghdad» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 3 = ["ואין", "מחזירין", "את"]) ∧
    (mayReset true true = false ∧ mayReset f false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «rav-hana-of-baghdad» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 4).take 6 = ["אמר", "רבי", "חנא", "בגדתאה", "אמר", "שמואל"]) ∧
    (chain.length = 2 ∧ chain.head? = some «rav-hana-of-baghdad») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ResettingABoneOnShabbat
