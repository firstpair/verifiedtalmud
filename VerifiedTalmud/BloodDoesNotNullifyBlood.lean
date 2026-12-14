import VerifiedTalmud.Catalog
/-! 36a:12–13. The first flag is the view that blood nullifies blood. Rabbi Yehuda rejects it, so even an actual mixture would not disqualify, and intent to mix does not either. The first flag marks an act that the verse itself disqualifies, the second Rabbi Yehuda’s reasoning that intent follows the act. Both hold for blood placed in the wrong part of the Sanctuary, so the question is why he does not dispute there. -/
namespace Talmud.BloodDoesNotNullifyBlood
open Catalog

def paragraph12 : List String := ["לערב", "דמן", "בדם", "הפסולין", "רבי", "יהודה", "לטעמיה", "דאמר", "אין", "דם", "מבטל", "דם", "ליתן", "את", "הניתנין", "למעלה", "למטה", "למטה", "למעלה", "רבי", "יהודה", "לטעמיה", "דאמר", "שלא", "למקומו", "נמי", "מקומו", "קרינא", "ביה"]
def paragraph13 : List String := ["וליפלוג", "בניתנין", "בפנים", "שנתנן", "בחוץ", "והניתנין", "בחוץ", "שנתנן", "בפנים"]

def words : List String := paragraph12 ++ paragraph13
abbrev mixedStillValid (bloodNullifiesBlood mixed : Bool) : Bool := !(mixed && bloodNullifiesBlood)
abbrev intentShouldDisqualify (actDisqualifies yehudaReasoning : Bool) : Bool := yehudaReasoning && actDisqualifies

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 5 = ["רבי", "יהודה", "לטעמיה", "דאמר", "אין"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 8 = ["רבי", "יהודה", "לטעמיה", "דאמר", "אין", "דם", "מבטל", "דם"]) ∧
    (mixedStillValid false m = true ∧ mixedStillValid true true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 29).take 5 = ["וליפלוג", "בניתנין", "בפנים", "שנתנן", "בחוץ"]) ∧
    (intentShouldDisqualify true true = true ∧ intentShouldDisqualify false y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.BloodDoesNotNullifyBlood
