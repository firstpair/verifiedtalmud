import VerifiedTalmud.Catalog
/-! 21a:3. Code the seafarers’ bird as zero and Jonah’s gourd as one. The explanation of Rav Yitzḥak son of Rav Yehuda is not coded. Rabba bar bar Ḥana then describes the plant he saw. The model compares the first and third explanations. -/
namespace Talmud.KikOilExplanations
open Catalog

def words : List String := ["ולא", "בשמן", "קיק", "וכו':", "מאי", "שמן", "קיק", "אמר", "שמואל", "שאילתינהו", "לכל", "נחותי", "ימא", "ואמרו", "לי", "עוף", "אחד", "יש", "בכרכי", "הים", "וקיק", "שמו", "רב", "יצחק", "בריה", "דרב", "יהודה", "אמר", "משחא", "דקאזא", "ריש", "לקיש", "אמר", "קיקיון", "דיונה", "אמר", "רבה", "בר", "בר", "חנה", "לדידי", "חזי", "לי", "קיקיון", "דיונה", "ולצלוליבא", "דמי", "ומדפשקי", "רבי", "ועל", "פום", "חנותא", "מדלן", "יתיה", "ומפרצידוהי", "עבדי", "משחא", "ובענפוהי", "נייחן", "כל", "בריחי", "דמערבא"]

abbrev gloss (p : Person) : Option Nat := if p = «shmuel-(amora)» then some 0 else if p = «rabbi-shimon-b-lakish» then some 1 else none

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 8).take 1 = ["שמואל"]) else
  if p = «rav-yitzhak-b-rav-yehudah» then decide ((words.drop 23).take 4 = ["יצחק", "בריה", "דרב", "יהודה"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 30).take 2 = ["ריש", "לקיש"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 36).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «jonah» then decide ((words.drop 34).take 1 = ["דיונה"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yitzhak-b-rav-yehudah» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «jonah» = true ∧
     (words.drop 15).take 7 = ["עוף", "אחד", "יש", "בכרכי", "הים", "וקיק", "שמו"]) ∧
    (gloss «shmuel-(amora)» = some 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yitzhak-b-rav-yehudah» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «jonah» = true ∧
     (words.drop 30).take 5 = ["ריש", "לקיש", "אמר", "קיקיון", "דיונה"] ∧
     (words.drop 35).take 10 = ["אמר", "רבה", "בר", "בר", "חנה", "לדידי", "חזי", "לי", "קיקיון", "דיונה"]) ∧
    (gloss «rabbi-shimon-b-lakish» = some 1 ∧ gloss «shmuel-(amora)» ≠ gloss «rabbi-shimon-b-lakish») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KikOilExplanations
