import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 54b:29. Version 1 is the first wording and version 2 the later one. Count the first and the later version once each. -/
namespace Talmud.GoodInTheSecondTablets
open Catalog

def words : List String := ["שאל", "רבי", "חנינא", "בן", "עגיל", "את", "רבי", "חייא", "בר", "אבא", "מפני", "מה", "בדברות", "הראשונות", "לא", "נאמר", "בהם", "טוב", "ובדברות", "האחרונות"]

abbrev saysGood (version : Nat) := decide (version = 2)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-agil» then decide ((words.drop 2).take 3 = ["חנינא", "בן", "עגיל"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 7).take 3 = ["חייא", "בר", "אבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-hanina-b-agil» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 12).take 6 = ["בדברות", "הראשונות", "לא", "נאמר", "בהם", "טוב"]) ∧
    (saysGood 1 = false ∧ saysGood 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (first later : Nat) :
    (inPassage «rabbi-hanina-b-agil» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 18).take 2 = ["ובדברות", "האחרונות"]) ∧
    (first = 1 → later = 1 → first + later = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.GoodInTheSecondTablets
