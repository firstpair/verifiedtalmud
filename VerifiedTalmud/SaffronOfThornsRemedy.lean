import VerifiedTalmud.Catalog
/-! 70a:17–18. Both chewed it. A true flag marks swallowing; Rav Pappa swallowed and Rav Pappi spat it out. The three flags mark grinding the safflower thorns, boiling them in wine, and drinking. -/
namespace Talmud.SaffronOfThornsRemedy
open Catalog

def paragraph17 : List String := ["מאי", "דלריא", "אמר", "רבי", "יהושע", "בן", "לוי", "סם", "דלריא", "דרדרא", "מאי", "דרדרא", "אמר", "אביי", "מוריקא", "דחוחי", "רב", "פפא", "אליס", "ובלע", "ליה", "רב", "פפי", "אליס", "ושדי", "ליה"]
def paragraph18 : List String := ["אמר", "אביי", "מי", "שאינו", "בקי", "בדרך", "ארץ", "ליתי", "ג'", "קפיזי", "קורטמי", "דחוחי", "ונידוקינהו", "ונישליקינהו", "בחמרא", "ונישתי", "אמר", "רבי", "יוחנן", "הן", "הן", "החזירוני", "לנערותי:"]

def words : List String := paragraph17 ++ paragraph18
abbrev differ (firstSwallows secondSwallows : Bool) := firstSwallows != secondSwallows
abbrev prepared (ground boiledInWine drunk : Bool) := ground && boiledInWine && drunk

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 3).take 4 = ["רבי", "יהושע", "בן", "לוי"]) else
  if p = «abaye» then decide ((words.drop 12).take 3 = ["אמר", "אביי", "מוריקא"]) else
  if p = «rav-pappa» then decide ((words.drop 16).take 3 = ["רב", "פפא", "אליס"]) else
  if p = «rav-pappi» then decide ((words.drop 21).take 3 = ["רב", "פפי", "אליס"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 42).take 4 = ["אמר", "רבי", "יוחנן", "הן"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-pappi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 16).take 10 = ["רב", "פפא", "אליס", "ובלע", "ליה", "רב", "פפי", "אליס", "ושדי", "ליה"]) ∧
    (differ true false = true ∧ differ a a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (g b d : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-pappi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 38).take 4 = ["ונידוקינהו", "ונישליקינהו", "בחמרא", "ונישתי"]) ∧
    (prepared g b d = true ↔ (g = true ∧ b = true ∧ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases b <;> cases d <;> decide

end Talmud.SaffronOfThornsRemedy
