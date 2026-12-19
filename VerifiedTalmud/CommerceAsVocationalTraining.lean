import VerifiedTalmud.Catalog
/-! 30b:14. The question presupposes agreement about teaching a trade. Additional commercial training does not detract from it. Read business instruction as sufficient for the first tanna. Only business without a craft separates this view from Rabbi Yehuda’s. -/
namespace Talmud.CommerceAsVocationalTraining
open Catalog

def words : List String := ["מאי", "בינייהו", "איכא", "בינייהו", "דאגמריה", "עיסקא"]

def context30bp13 : List String := ["רבי", "יהודה", "אומר", "כל", "שאינו", "מלמדו", "אומנות", "מלמדו", "ליסטות", "ליסטות", "ס\"ד", "אלא", "כאילו", "מלמדו", "ליסטות"]
def fulfills (yehuda craft commerce : Bool) := craft || (!yehuda && commerce)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context30bp13.drop 0).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

theorem textualCase (y business : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 2 = ["מאי", "בינייהו"]) ∧
    (fulfills y true business = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases business <;> decide

theorem consequence (craft business : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 2).take 4 = ["איכא", "בינייהו", "דאגמריה", "עיסקא"]) ∧
    (fulfills false craft business ≠ fulfills true craft business ↔ craft = false ∧ business = true) := by
  refine ⟨by decide, ?_⟩
  cases craft <;> cases business <;> decide

end Talmud.CommerceAsVocationalTraining
