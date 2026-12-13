import VerifiedTalmud.Catalog
/-! 101b:12. Within the named classes of domesticated animals, wild animals and birds, the broad rule and the Sages’ narrower rule diverge exactly on nonkosher animals. For members of the named classes, varying kosher status affects only the Sages’ test. Here membership restricts the model to those classes. -/
namespace Talmud.SpeciesAndTheLivingLimb
open Catalog

def words : List String := ["ת\"ר", "אבר", "מן", "החי", "נוהג", "בבהמה", "חיה", "ועוף", "בין", "טמאין", "ובין", "טהורין", "דברי", "רבי", "יהודה", "ורבי", "אלעזר", "וחכמים", "אומרים", "אינו", "נוהג", "אלא", "בטהורין"]

def applies (broad clean member : Bool) := member && (broad || clean)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 13).take 2 = ["רבי", "יהודה"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 15).take 2 = ["ורבי", "אלעזר"]) else
  false

theorem textualCase (c m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 4).take 8 = ["נוהג", "בבהמה", "חיה", "ועוף", "בין", "טמאין", "ובין", "טהורין"] ∧
     (words.drop 19).take 4 = ["אינו", "נוהג", "אלא", "בטהורין"]) ∧
    (applies true c m ≠ applies false c m ↔ m = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases m <;> decide

theorem consequence (broad m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 8).take 4 = ["בין", "טמאין", "ובין", "טהורין"] ∧
     (words.drop 17).take 6 = ["וחכמים", "אומרים", "אינו", "נוהג", "אלא", "בטהורין"]) ∧
    (applies broad true m ≠ applies broad false m ↔ broad = false ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases broad <;> cases m <;> decide

end Talmud.SpeciesAndTheLivingLimb
