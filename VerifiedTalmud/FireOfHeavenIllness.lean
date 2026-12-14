import VerifiedTalmud.Catalog
/-! 41a:6–7. A true flag denotes the fire of Heaven that afflicts the sick. A false flag denotes the ordinary fire of the furnace. The flag records that his appointed end has come. The saying is attributed through Rabbi Alexandri to Rabbi Ḥiyya bar Abba or to Rabbi Yehoshua ben Levi. -/
namespace Talmud.FireOfHeavenIllness
open Catalog

def paragraph6 : List String := ["ואמר", "ר'", "אלכסנדרי", "אמר", "ר'", "חייא", "בר", "אבא", "גדול", "נס", "שנעשה", "לחולה", "יותר", "מן", "הנס", "שנעשה", "לחנניה", "מישאל", "ועזריה", "של", "חנניה", "מישאל", "ועזריה", "אש", "של", "הדיוט", "והכל", "יכולים", "לכבותה", "וזו", "של", "חולה", "של", "שמים", "היא", "ומי", "יכול", "לכבותה"]
def paragraph7 : List String := ["ואמר", "ר'", "אלכסנדרי", "אמר", "ר'", "חייא", "בר", "אבא", "ואמרי", "לה", "אמר", "ר'", "יהושע", "בן", "לוי", "כיון", "שהגיע", "קיצו", "של", "אדם", "הכל", "מושלים", "בו", "שנאמר", "(בראשית", "ד,", "יד)", "והיה", "כל", "מוצאי", "יהרגני", "רב", "אמר", "מן", "הדין", "קרא", "(תהלים", "קיט,", "צא)", "למשפטיך", "עמדו", "היום", "כי", "הכל", "עבדיך"]

def words : List String := paragraph6 ++ paragraph7
abbrev canExtinguish (heavenly : Bool) := !heavenly
abbrev allRule (timeCame : Bool) := timeCame

def inPassage (p : Person) : Bool :=
  if p = «rabbi-alexandri» then decide ((words.drop 2).take 1 = ["אלכסנדרי"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 5).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 50).take 3 = ["יהושע", "בן", "לוי"]) else
  if p = «chananiah-mishael-and-azariah» then decide ((words.drop 16).take 3 = ["לחנניה", "מישאל", "ועזריה"]) else
  if p = «rav» then decide ((words.drop 69).take 3 = ["רב", "אמר", "מן"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-alexandri» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «chananiah-mishael-and-azariah» = true ∧
     inPassage «rav» = true ∧
     (words.drop 23).take 6 = ["אש", "של", "הדיוט", "והכל", "יכולים", "לכבותה"]) ∧
    (canExtinguish h = true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-alexandri» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «chananiah-mishael-and-azariah» = true ∧
     inPassage «rav» = true ∧
     (words.drop 53).take 8 = ["כיון", "שהגיע", "קיצו", "של", "אדם", "הכל", "מושלים", "בו"]) ∧
    (allRule t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.FireOfHeavenIllness
