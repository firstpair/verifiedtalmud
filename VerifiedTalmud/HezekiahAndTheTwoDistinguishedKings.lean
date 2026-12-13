import VerifiedTalmud.Catalog
/-! 16b:18. The citation naming Hezekiah ends with the same name that opens the answer identifying two outstanding family members. Check the two occurrences independently of the spelling of Solomon’s prefixed name. Compare the two four-word expressions starting with the same locative. Their first words agree and the three words following them differ. This identifies the transition from citation to interpretation. -/
namespace Talmud.HezekiahAndTheTwoDistinguishedKings
open Catalog

def words : List String := ["וכן", "הוא", "אומר", "(דברי", "הימים", "ב", "לב,", "לג)", "וישכב", "חזקיהו", "עם", "אבותיו", "ויקברוהו", "במעלה", "קברי", "בני", "דוד", "ואמר", "ר'", "אלעזר", "במעלה", "אצל", "מעולים", "שבמשפחה", "ומאן", "נינהו", "דוד", "ושלמה"]

def david := (List.range words.length).filter fun n => words[n]? == words[16]?

def inPassage (p : Person) : Bool :=
  if p = «hezekiah» then decide ((words.drop 9).take 1 = ["חזקיהו"]) else
  if p = «king-david» then decide ((words.drop 16).take 1 = ["דוד"]) else
  if p = «king-solomon» then decide ((words.drop 27).take 1 = ["ושלמה"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 19).take 1 = ["אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «hezekiah» = true ∧
     inPassage «king-david» = true ∧
     inPassage «king-solomon» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 8).take 4 = ["וישכב", "חזקיהו", "עם", "אבותיו"] ∧
     (words.drop 13).take 4 = ["במעלה", "קברי", "בני", "דוד"] ∧
     (words.drop 24).take 4 = ["ומאן", "נינהו", "דוד", "ושלמה"]) ∧
    (david = [16, 26] ∧ david.getLast? = some (words.length-2)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «hezekiah» = true ∧
     inPassage «king-david» = true ∧
     inPassage «king-solomon» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 13).take 4 = ["במעלה", "קברי", "בני", "דוד"] ∧
     (words.drop 20).take 4 = ["במעלה", "אצל", "מעולים", "שבמשפחה"]) ∧
    (let i := 13; let j := 20; words[i]? = words[j]? ∧ (words.drop (i+1)).take 3 ≠ (words.drop (j+1)).take 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HezekiahAndTheTwoDistinguishedKings
