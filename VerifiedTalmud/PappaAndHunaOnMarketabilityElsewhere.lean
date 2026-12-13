import VerifiedTalmud.Catalog
/-! 7b:13. Represent movables by saleability in either place, land by the separate best-quality requirement. An outside buyer changes the answer only for a movable without a local buyer. When a local buyer is available, varying the quality requirement changes the result exactly on the land branch in this model. -/
namespace Talmud.PappaAndHunaOnMarketabilityElsewhere
open Catalog

def words : List String := ["אלא", "כי", "אתא", "רב", "פפא", "ורב", "הונא", "בריה", "דרב", "יהושע", "מבי", "רב", "פרשוה", "כל", "מילי", "מיטב", "הוא", "דאי", "לא", "מזדבן", "הכא", "מזדבן", "במתא", "אחריתי", "לבר", "מארעא", "דליתיב", "ליה", "ממיטב", "כי", "היכי", "דלקפוץ", "עלה", "זבינא:"]

def acceptable (land localSale remoteSale best : Bool) := if land then best else localSale || remoteSale

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 3).take 2 = ["רב", "פפא"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 6).take 4 = ["הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (l x b : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 13).take 4 = ["כל", "מילי", "מיטב", "הוא"] ∧
     (words.drop 17).take 7 = ["דאי", "לא", "מזדבן", "הכא", "מזדבן", "במתא", "אחריתי"] ∧
     (words.drop 24).take 2 = ["לבר", "מארעא"]) ∧
    (acceptable l x true b ≠ acceptable l x false b ↔ l = false ∧ x = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases x <;> cases b <;> decide

theorem consequence (l y : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 24).take 2 = ["לבר", "מארעא"] ∧
     (words.drop 26).take 3 = ["דליתיב", "ליה", "ממיטב"] ∧
     (words.drop 29).take 5 = ["כי", "היכי", "דלקפוץ", "עלה", "זבינא:"]) ∧
    (acceptable l true y true ≠ acceptable l true y false ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases y <;> decide

end Talmud.PappaAndHunaOnMarketabilityElsewhere
