import VerifiedTalmud.Catalog
/-! 17a:10. The account excludes any greeting in which the other person spoke first, regardless of identity or setting. The text explicitly includes a non-Jew in the marketplace. The last two flags identify that encounter. -/
namespace Talmud.ZakkaiGreetsFirstInTheMarket
open Catalog

def words : List String := ["אמרו", "עליו", "על", "רבן", "יוחנן", "בן", "זכאי", "שלא", "הקדימו", "אדם", "שלום", "מעולם", "ואפילו", "נכרי", "בשוק."]

abbrev fitsReport (otherFirst : Bool) (_nonJew _market : Bool) := !otherFirst

def inPassage (p : Person) : Bool :=
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 3).take 4 = ["רבן", "יוחנן", "בן", "זכאי"]) else
  false

theorem textualCase (n m : Bool) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 7).take 5 = ["שלא", "הקדימו", "אדם", "שלום", "מעולם"]) ∧
    (fitsReport true n m = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases m <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 12).take 3 = ["ואפילו", "נכרי", "בשוק."]) ∧
    (fitsReport o true true = true ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.ZakkaiGreetsFirstInTheMarket
