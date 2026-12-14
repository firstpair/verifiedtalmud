import VerifiedTalmud.Catalog
/-! 26a:29. The first flag marks forgetting the oath, the second forgetting the object; one refrains from the oath only because of the object, and from the object only because of the oath, so the two lapses are alike. Ravina is taken as ravina-(i), Rav Ashi’s colleague. Without either lapse there is no unwitting oath. -/
namespace Talmud.ForgettingTheOathOrTheObject
open Catalog

def words : List String := ["א\"ל", "רבינא", "לרב", "אשי", "כלום", "פריש", "משבועה", "אלא", "משום", "חפץ", "כלום", "פריש", "מחפץ", "אלא", "משום", "שבועה", "אלא", "לא", "שנא"]

abbrev lapseCounts (oathForgotten objectForgotten : Bool) := oathForgotten || objectForgotten

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 1).take 3 = ["רבינא", "לרב", "אשי"]) else
  if p = «rav-ashi» then decide ((words.drop 2).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 4).take 6 = ["כלום", "פריש", "משבועה", "אלא", "משום", "חפץ"]) ∧
    (lapseCounts false true = true ∧ lapseCounts true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence  :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 16).take 3 = ["אלא", "לא", "שנא"]) ∧
    (lapseCounts false false = false ∧ lapseCounts true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ForgettingTheOathOrTheObject
