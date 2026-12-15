import VerifiedTalmud.Catalog
/-! 51b:14. The Gemara relates a habit of Rabba bar Rav Ḥanan on Shabbat. The flag marks setting out from Artibbena. He used to come from Artibbena to Pumbedita. The flags mark the two ends of the walk. -/
namespace Talmud.RabbaBarRavHanansShabbatWalk
open Catalog

def words : List String := ["רבה", "בר", "רב", "חנן", "הוה", "רגיל", "דאתי", "מארטיבנא", "לפומבדיתא"]

abbrev habit (p : Person) (fromArtibbena : Bool) : Bool := decide (p = «rabbah-b-rav-chanan») && fromArtibbena
abbrev reaches (fromArtibbena toPumbedita : Bool) : Bool := fromArtibbena && toPumbedita

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-chanan» then decide ((words.drop 0).take 4 = ["רבה", "בר", "רב", "חנן"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbah-b-rav-chanan» = true ∧
     (words.drop 0).take 6 = ["רבה", "בר", "רב", "חנן", "הוה", "רגיל"]) ∧
    (habit «rabbah-b-rav-chanan» a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a p : Bool) :
    (inPassage «rabbah-b-rav-chanan» = true ∧
     (words.drop 6).take 3 = ["דאתי", "מארטיבנא", "לפומבדיתא"]) ∧
    (reaches (habit «rabbah-b-rav-chanan» a) p = (a && p)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases p <;> decide

end Talmud.RabbaBarRavHanansShabbatWalk
