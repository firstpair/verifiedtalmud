import VerifiedTalmud.Catalog
/-! 27b:17–18. A true flag marks a kind fit for the altar, such as a female set aside for a burnt offering. A false flag marks a non-kosher or blemished animal. The opposing view lets it be sold without a blemish. Rav says the Mishnah does not follow it. -/
namespace Talmud.FemaleSetAsideForBurnt
open Catalog

def paragraph17 : List String := ["הרי", "אלו", "לעולה", "ימכרו", "ויביא", "בדמיו", "עולה", "טעמא", "דבהמה", "טמאה", "ובעלת", "מום", "דלא", "חזיין", "לא", "בעיין", "מומא", "אבל", "מפריש", "נקבה", "לאשם", "או", "לעולה", "בעיין", "מומא"]
def paragraph18 : List String := ["א\"ר", "יהודה", "אמר", "רב", "מתני'", "דלא", "כר\"ש", "דתנן", "ר\"ש", "אומר", "תימכר", "שלא", "במום"]

def words : List String := paragraph17 ++ paragraph18
abbrev needsBlemish (fitKind : Bool) := fitKind
abbrev shimonNeeds (_fitKind : Bool) := false

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 26).take 2 = ["יהודה", "אמר"]) else
  if p = «rav» then decide ((words.drop 27).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 12).take 5 = ["דלא", "חזיין", "לא", "בעיין", "מומא"] ∧
     (words.drop 15).take 2 = ["בעיין", "מומא"]) ∧
    (needsBlemish k = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 35).take 3 = ["תימכר", "שלא", "במום"]) ∧
    (needsBlemish k ≠ shimonNeeds k ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.FemaleSetAsideForBurnt
