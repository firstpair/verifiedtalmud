import VerifiedTalmud.Catalog
/-! 101a:14–15. The flags mark a blind man, a layman, and whether laymen may serve. A blind man is excluded whatever else holds. Had a Sanhedrin been required, the blind would already be excluded by Rav Yosef’s teaching that a court is free of all blemish. Since the verse had to exclude the blind, laymen may serve. -/
namespace Talmud.LaymenAndTheBlindAtHalitza
open Catalog

def paragraph14 : List String := ["ורבי", "יהודה", "הדיוטות", "מנא", "ליה", "נפקא", "ליה", "מלעיני", "דאמר", "מר", "לעיני", "פרט", "לסומים"]
def paragraph15 : List String := ["ומדאיצטריך", "לעיני", "למעוטי", "סומים", "ש\"מ", "דאפילו", "הדיוטות", "דאי", "סלקא", "דעתך", "סנהדרין", "בעינן", "למה", "לי", "למעוטי", "סומין", "מדתני", "רב", "יוסף", "נפקא", "דתני", "רב", "יוסף", "כשם", "שב\"ד", "מנוקים", "בצדק", "כך", "ב\"ד", "מנוקים", "מכל", "מום"]

def words : List String := paragraph14 ++ paragraph15
abbrev fitJudge (blind layman laymenAllowed : Bool) : Bool := !blind && (!layman || laymenAllowed)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 2 = ["ורבי", "יהודה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 30).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (l a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 10).take 3 = ["לעיני", "פרט", "לסומים"]) ∧
    (fitJudge true l a = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases a <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 13).take 4 = ["ומדאיצטריך", "לעיני", "למעוטי", "סומים"]) ∧
    (fitJudge false true true = true ∧ fitJudge false l false = !l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.LaymenAndTheBlindAtHalitza
