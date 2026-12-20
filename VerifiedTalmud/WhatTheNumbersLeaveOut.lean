import VerifiedTalmud.Catalog
import VerifiedTalmud.TwoWaysOutAndTheOpeningVerb
/-! 3a:4. For this question choose one proposed exclusion at a time. If the canopy works, the response instead excludes exchange suggested by the analogy to Ephron’s field. The two readings still single out distinct proposals. The continuation considers extending ḥalitza to marriage. Adding that release would fill the one missing entry in the ordinary list, while leaving the levirate list unchanged. -/
namespace Talmud.WhatTheNumbersLeaveOut
open Catalog

def words : List String := ["מניינא", "דרישא", "למעוטי", "מאי", "מניינא", "דסיפא", "למעוטי", "מאי"]
def context3ap5 : List String := ["מניינא", "דרישא", "למעוטי", "חופה", "ולרב", "הונא", "דאמר", "חופה", "קונה", "מק\"ו", "למעוטי", "מאי"]
def context3ap6 : List String := ["למעוטי", "חליפין", "ס\"ד", "אמינא", "הואיל", "וגמר", "קיחה", "קיחה", "משדה", "עפרון", "מה", "שדה", "מקניא", "בחליפין", "אף", "אשה", "נמי", "מקניא", "בחליפין", "קמ\"ל"]
def context3bp2 : List String := ["מניינא", "דסיפא", "למעוטי", "מאי", "למעוטי", "חליצה", "סד\"א", "תיתי", "בק\"ו", "מיבמה", "מה", "יבמה", "שאינה", "יוצאה", "בגט", "יוצאה", "בחליצה", "זו", "שיוצאה", "בגט", "אינו", "דין", "שיוצאה", "בחליצה", "קמ\"ל"]


open TwoWaysOutAndTheOpeningVerb
def excludedProposal (canopyWorks exchange : Bool) := canopyWorks == exchange

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((context3ap5.drop 4).take 2 = ["ולרב", "הונא"]) else
  if p = «efron» then decide ((context3ap6.drop 8).take 2 = ["משדה", "עפרון"]) else
  false

theorem entry (c : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «efron» = true ∧
     (context3ap5.drop 0).take 4 = ["מניינא", "דרישא", "למעוטי", "חופה"] ∧
     (context3ap6.drop 0).take 2 = ["למעוטי", "חליפין"] ∧
     (words.drop 0).take 4 = ["מניינא", "דרישא", "למעוטי", "מאי"]) ∧
    (excludedProposal c false ≠ excludedProposal c true ∧ (excludedProposal c true = true ↔ c = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem exitList (e : ExitMode) :
    ((context3bp2.drop 4).take 2 = ["למעוטי", "חליצה"] ∧
     (context3bp2.drop 10).take 7 = ["מה", "יבמה", "שאינה", "יוצאה", "בגט", "יוצאה", "בחליצה"] ∧
     (words.drop 4).take 4 = ["מניינא", "דסיפא", "למעוטי", "מאי"]) ∧
    ((exits false e = false ↔ e = ExitMode.release) ∧ (e = ExitMode.release → exits true e = true)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.WhatTheNumbersLeaveOut
