import VerifiedTalmud.Catalog
/-! 74b:7. The first flag says the gentile wants the work for his own benefit, the second that his aim is to make the Jew transgress. Rava rules that he cuts and is not killed: the gentile wants the fodder. Then the only aim is the transgression, so he must let himself be killed rather than cut, whoever profits otherwise. -/
namespace Talmud.CuttingGrassUnderThreatOnShabbat
open Catalog

def words : List String := ["ואזדא", "רבא", "לטעמיה", "דאמר", "רבא", "עכו\"ם", "דאמר", "ליה", "להאי", "ישראל", "קטול", "אספסתא", "בשבתא", "ושדי", "לחיותא", "ואי", "לא", "קטילנא", "לך", "ליקטיל", "ולא", "לקטליה", "שדי", "לנהרא", "ליקטליה", "ולא", "ליקטול", "מ\"ט", "לעבורי", "מילתא", "קא", "בעי"]

abbrev submit (forHisBenefit aimIsTransgression : Bool) : Bool := forHisBenefit && !aimIsTransgression

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 3).take 2 = ["דאמר", "רבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 10).take 5 = ["קטול", "אספסתא", "בשבתא", "ושדי", "לחיותא"]) ∧
    (submit true false = true ∧ submit true a = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 22).take 5 = ["שדי", "לנהרא", "ליקטליה", "ולא", "ליקטול"]) ∧
    (submit b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.CuttingGrassUnderThreatOnShabbat
