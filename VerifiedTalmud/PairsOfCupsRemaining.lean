import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 80a:5–6. A true flag marks cups offered two at a time. Read the single remaining item as one pair, as explained to Rabbi Yirmeya bar Taḥlifa, among k pairs. -/
namespace Talmud.PairsOfCupsRemaining
open Catalog

def paragraph5 : List String := ["גמ׳", "א\"ר", "אלעזר", "לא", "הכשיר", "ר\"א", "אלא", "שנים", "שנים", "אבל", "אחד", "אחד", "לא"]
def paragraph6 : List String := ["מתיב", "רב", "דימי", "וחכמים", "אומרים", "אפילו", "קרבו", "כולן", "חוץ", "מאחד", "מהן", "ישפך", "לאמה", "אמר", "ליה", "רבי", "יעקב", "לרבי", "ירמיה", "בר", "תחליפא", "אסברא", "לך", "מאי", "אחד", "זוג", "אחד"]

def words : List String := paragraph5 ++ paragraph6
abbrev valid (paired : Bool) := paired

def inPassage (p : Person) : Bool :=
  if p = «rav-yirmeyah-b-tahlifa» then decide ((words.drop 31).take 3 = ["ירמיה", "בר", "תחליפא"]) else
  if p = «rav-dimi» then decide ((words.drop 13).take 3 = ["מתיב", "רב", "דימי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-yirmeyah-b-tahlifa» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 7).take 6 = ["שנים", "שנים", "אבל", "אחד", "אחד", "לא"]) ∧
    (valid p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (k : Nat) :
    (inPassage «rav-yirmeyah-b-tahlifa» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 36).take 4 = ["מאי", "אחד", "זוג", "אחד"]) ∧
    (1 ≤ k → 2*k - 2 = 2*(k-1)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PairsOfCupsRemaining
