import VerifiedTalmud.Catalog
/-! 10b:2–3. Perhaps “you shall celebrate it” means only that they should hold a celebration, with no offering. The flags mark explicit mention of sacrifices and a celebration. Moses said, “You must also give us sacrifices and burnt offerings”: once sacrifices are named, the celebration is an offering. -/
namespace Talmud.CelebrateOrSacrifice
open Catalog

def paragraph2 : List String := ["חגיגות:", "מיכתב", "כתיבן", "לא", "צריכא", "לכדאמר", "ליה", "רב", "פפא", "לאביי", "ממאי", "דהאי", "וחגותם", "אותו", "חג", "לה'", "זביחה", "דלמא", "חוגו", "חגא", "קאמר", "רחמנא"]
def paragraph3 : List String := ["אלא", "מעתה", "דכתיב", "(שמות", "ה,", "א)", "ויחוגו", "לי", "במדבר", "הכי", "נמי", "דחוגו", "חגא", "הוא", "וכי", "תימא", "הכי", "נמי", "והכתיב", "(שמות", "י,", "כה)", "ויאמר", "משה", "גם", "אתה", "תתן", "בידינו", "זבחים", "ועולות"]

def words : List String := paragraph2 ++ paragraph3
abbrev isOffering (sacrificesNamed celebrate : Bool) : Bool := sacrificesNamed

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 7).take 3 = ["רב", "פפא", "לאביי"]) else
  if p = «abaye» then decide ((words.drop 9).take 1 = ["לאביי"]) else
  if p = «moses» then decide ((words.drop 44).take 2 = ["ויאמר", "משה"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     inPassage «moses» = true ∧
     (words.drop 17).take 5 = ["דלמא", "חוגו", "חגא", "קאמר", "רחמנא"]) ∧
    (isOffering false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     inPassage «moses» = true ∧
     (words.drop 46).take 6 = ["גם", "אתה", "תתן", "בידינו", "זבחים", "ועולות"]) ∧
    (isOffering true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CelebrateOrSacrifice
