import VerifiedTalmud.Catalog
/-! 18b:12. The first flag marks defilement before drinking, the second defilement afterward. The first amen covers defilement already committed, which the water examines. Not from now: only when she becomes defiled later do the waters rise and examine her. -/
namespace Talmud.AmenForTheFutureDefilement
open Catalog

def words : List String := ["ר\"מ", "אומר", "אמן", "שלא", "נטמאתי", "וכו'", "תניא", "לא", "כשאמר", "ר\"מ", "אמן", "שלא", "אטמא", "שאם", "תטמא", "מים", "בודקין", "אותה", "מעכשיו", "אלא", "לכשתטמא", "מים", "מערערין", "אותה", "ובודקין", "אותה"]

abbrev waterActs (defiledNow defiledLater : Bool) : Bool := defiledNow || defiledLater

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 0).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 2).take 3 = ["אמן", "שלא", "נטמאתי"]) ∧
    (waterActs true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 20).take 4 = ["לכשתטמא", "מים", "מערערין", "אותה"]) ∧
    (waterActs n true = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.AmenForTheFutureDefilement
