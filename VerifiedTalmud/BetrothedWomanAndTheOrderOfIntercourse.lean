import VerifiedTalmud.Catalog
/-! 24b:2–3. The first flag says the husband’s intercourse preceded the paramour’s, the second that she is married, not betrothed. Rabbi Aḥa bar Ḥanina brought a baraita from the South that she drinks only if the husband came first. He is identified with the catalog’s Rabbi Aḥa son of Rabbi Ḥanina. The flags are the same. If the betrothed husband lay with her in her father’s house, his intercourse came first, so a separate verse is needed to exclude a betrothed woman. -/
namespace Talmud.BetrothedWomanAndTheOrderOfIntercourse
open Catalog

def paragraph2 : List String := ["אלא", "טעמא", "דכתיבי", "הני", "קראי", "הא", "לאו", "הכי", "הוה", "אמינא", "ארוסה", "שתיא", "והא", "כי", "אתא", "רבי", "אחא", "בר", "חנינא", "מדרומא", "אתא", "ואייתי", "מתניתא", "בידיה", "(במדבר", "ה,", "כ)", "מבלעדי", "אישך", "משקדמה", "שכיבת", "בעל", "לבועל", "ולא", "שקדמה", "שכיבת", "בועל", "לבעל"]
def paragraph3 : List String := ["אמר", "רמי", "בר", "חמא", "משכחת", "לה", "כגון", "שבא", "עליה", "ארוס", "בבית", "אביה"]

def words : List String := paragraph2 ++ paragraph3
abbrev drinks (husbandFirst married : Bool) : Bool := husbandFirst && married
abbrev brought (p : Person) : Bool := decide (p = «rabbi-aha-b-rabbi-hanina»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-aha-b-rabbi-hanina» then decide ((words.drop 15).take 4 = ["רבי", "אחא", "בר", "חנינא"]) else
  if p = «rami-b-hama» then decide ((words.drop 39).take 3 = ["רמי", "בר", "חמא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-aha-b-rabbi-hanina» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 29).take 9 = ["משקדמה", "שכיבת", "בעל", "לבועל", "ולא", "שקדמה", "שכיבת", "בועל", "לבעל"]) ∧
    (brought «rabbi-aha-b-rabbi-hanina» = true ∧ drinks false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (h m : Bool) :
    (inPassage «rabbi-aha-b-rabbi-hanina» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 42).take 8 = ["משכחת", "לה", "כגון", "שבא", "עליה", "ארוס", "בבית", "אביה"]) ∧
    (drinks true false = false ∧ drinks true true = true ∧ (drinks h m = true ↔ h = true ∧ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases m <;> decide

end Talmud.BetrothedWomanAndTheOrderOfIntercourse
