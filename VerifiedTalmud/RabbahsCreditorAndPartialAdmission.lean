import VerifiedTalmud.Catalog
/-! 3a:17–18. Track admitted and contested portions of one claim. This test only concerns the admission route to an oath. Use the presumption of restraint before the creditor as a defeater of the intended denial. -/
namespace Talmud.RabbahsCreditorAndPartialAdmission
open Catalog

def paragraph17 : List String := ["מאי", "שלא", "תהא", "הודאת", "פיו", "גדולה", "מהעדאת", "עדי'", "מק\"ו", "שלא", "תאמר", "הודאת", "פיו", "הוא", "דרמיא", "רחמנא", "שבועה", "עליה", "כדרבה"]
def paragraph18 : List String := ["דאמר", "רבה", "מפני", "מה", "אמרה", "תורה", "מודה", "מקצת", "הטענה", "ישבע", "חזקה", "אין", "אדם", "מעיז", "פניו", "בפני", "בע\"ח", "והאי", "בכוליה", "בעי", "דנכפריה", "והא", "דלא", "כפריה", "משום", "דאין", "אדם", "מעיז", "פניו"]

def words : List String := paragraph17 ++ paragraph18
abbrev oathCase (admits contests : Bool) := admits && contests
abbrev deniesAll (wants restrained : Bool) := wants && !restrained

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 20).take 1 = ["רבה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 19).take 10 = ["דאמר", "רבה", "מפני", "מה", "אמרה", "תורה", "מודה", "מקצת", "הטענה", "ישבע"]) ∧
    (oathCase true c = c ∧ oathCase false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 36).take 4 = ["והאי", "בכוליה", "בעי", "דנכפריה"] ∧
     (words.drop 43).take 5 = ["משום", "דאין", "אדם", "מעיז", "פניו"]) ∧
    (deniesAll true r = !r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RabbahsCreditorAndPartialAdmission
