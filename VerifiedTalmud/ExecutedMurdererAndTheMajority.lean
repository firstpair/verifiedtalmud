import VerifiedTalmud.Catalog
/-! 11b:5–6. The Merciful One says kill him, though he might be a tereifa, whose killer is exempt; so we follow the majority, who are not tereifot. The flag marks following the majority. Plain Rav Kahana, who says this, is left unnamed. Examining the body would disgrace it, so no examination is made; the flag marks the disgrace. -/
namespace Talmud.ExecutedMurdererAndTheMajority
open Catalog

def paragraph5 : List String := ["רב", "כהנא", "אמר", "אתיא", "מהורג", "את", "הנפש", "דאמר", "רחמנא", "קטליה", "וליחוש", "דלמא", "טרפה", "הוה", "אלא", "לאו", "משום", "דאמרינן", "זיל", "בתר", "רובא"]
def paragraph6 : List String := ["וכי", "תימא", "דבדקינן", "ליה", "הא", "קא", "מינוול", "וכי", "תימא", "משום", "איבוד", "נשמה", "דהאי", "נינווליה", "וניחוש", "שמא", "במקום", "סייף", "נקב", "הוה"]

def words : List String := paragraph5 ++ paragraph6
abbrev executes (followMajority : Bool) : Bool := followMajority
abbrev examineCorpse (disgraced : Bool) : Bool := !disgraced

theorem textualCase (m : Bool) :
    ((words.drop 14).take 7 = ["אלא", "לאו", "משום", "דאמרינן", "זיל", "בתר", "רובא"]) ∧
    (executes true = true ∧ executes false = false ∧ executes m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (d : Bool) :
    ((words.drop 21).take 7 = ["וכי", "תימא", "דבדקינן", "ליה", "הא", "קא", "מינוול"]) ∧
    (examineCorpse true = false ∧ examineCorpse false = true ∧ examineCorpse d = !d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ExecutedMurdererAndTheMajority
