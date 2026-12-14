import VerifiedTalmud.Catalog
/-! 92a:10–12. The first flag marks the large roof or courtyard; the second marks an area breached along its whole width into its neighbour. The residents of the large area count in the small one, so the small area, fully open to the large, is forbidden. -/
namespace Talmud.LargeRoofBesideSmall
open Catalog

def paragraph10 : List String := ["לרב", "קתני", "גג", "דומיא", "דחצר", "מה", "חצר", "מנכרא", "מחיצתא", "אף", "גג", "נמי", "מנכרא", "מחיצתא"]
def paragraph11 : List String := ["ולשמואל", "גג", "דומיא", "דחצר", "מה", "חצר", "דקא", "דרסי", "לה", "רבים", "אף", "גג", "נמי", "דקא", "דרסי", "ליה", "רבים"]
def paragraph12 : List String := ["יתיב", "רבה", "ורבי", "זירא", "ורבה", "בר", "רב", "חנן", "ויתיב", "אביי", "גבייהו", "ויתבי", "וקאמרי", "שמע", "מינה", "ממתניתין", "דיורי", "גדולה", "בקטנה", "ואין", "דיורי", "קטנה", "בגדולה"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev permitted (large breachedFully : Bool) := large || !breachedFully

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 1 = ["לרב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 14).take 1 = ["ולשמואל"]) else
  if p = «rav-zera» then decide ((words.drop 34).take 1 = ["זירא"]) else
  if p = «rabbah-b-rav-chanan» then decide ((words.drop 35).take 4 = ["ורבה", "בר", "רב", "חנן"]) else
  if p = «abaye» then decide ((words.drop 40).take 1 = ["אביי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbah-b-rav-chanan» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 5).take 9 = ["מה", "חצר", "מנכרא", "מחיצתא", "אף", "גג", "נמי", "מנכרא", "מחיצתא"]) ∧
    (permitted true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbah-b-rav-chanan» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 47).take 7 = ["דיורי", "גדולה", "בקטנה", "ואין", "דיורי", "קטנה", "בגדולה"]) ∧
    (permitted l true = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.LargeRoofBesideSmall
