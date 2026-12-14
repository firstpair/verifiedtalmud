import VerifiedTalmud.Catalog
/-! 19b:14–17. Rav Yehuda in the name of Shmuel compares it to the blood of a slaughtered ox. The first flag marks the start of the knife stroke and the second the whole slaughter; the mishna’s wording points to the start of the stroke. The first flag marks bird’s blood and the second that the bird is alive. Ulla compares it to the blood of a live bird. Zeiri’s report in the name of Rabbi Ḥanina, a head louse, is a third view not modeled here. -/
namespace Talmud.WhatColourIsRed
open Catalog

def paragraph14 : List String := ["איזהו", "אדום", "כדם", "המכה", "מאי", "כדם", "המכה", "אמר", "רב", "יהודה", "אמר", "שמואל", "כדם", "שור", "שחוט"]
def paragraph15 : List String := ["ולימא", "כדם", "שחיטה", "אי", "אמר", "כדם", "שחיטה", "הוה", "אמינא", "ככולה", "שחיטה", "קמ\"ל", "כדם", "המכה", "כתחילת", "הכאה", "של", "סכין"]
def paragraph16 : List String := ["עולא", "אמר", "כדם", "צפור", "חיה", "איבעיא", "להו", "חיה", "לאפוקי", "שחוט", "או", "דלמא", "לאפוקי", "כחוש", "תיקו"]
def paragraph17 : List String := ["זעירי", "אמר", "רבי", "חנינא", "כדם", "מאכולת", "של", "ראש", "מיתיבי", "הרגה", "מאכולת", "הרי", "זה", "תולה", "בה", "מאי", "לאו", "דכוליה", "גופה", "לא", "דראשה"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
abbrev woundRed (startOfCut wholeSlaughter : Bool) := startOfCut && !wholeSlaughter
abbrev ullaRed (bird alive : Bool) := bird && alive

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 7).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 10).take 2 = ["אמר", "שמואל"]) else
  if p = «ulla» then decide ((words.drop 33).take 2 = ["עולא", "אמר"]) else
  if p = «zeiri» then decide ((words.drop 48).take 2 = ["זעירי", "אמר"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 50).take 2 = ["רבי", "חנינא"]) else
  false

theorem textualCase (s w : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «ulla» = true ∧
     inPassage «zeiri» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 29).take 4 = ["כתחילת", "הכאה", "של", "סכין"]) ∧
    (woundRed s w = true ↔ s = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases w <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «ulla» = true ∧
     inPassage «zeiri» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 33).take 5 = ["עולא", "אמר", "כדם", "צפור", "חיה"]) ∧
    (ullaRed b true = b ∧ ullaRed b false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.WhatColourIsRed
