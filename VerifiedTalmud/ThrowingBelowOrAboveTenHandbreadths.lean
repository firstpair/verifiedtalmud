import VerifiedTalmud.Catalog
/-! 4b:1–2. The first flag chooses the side on which they dispute below ten handbreadths, the second Rabbi Akiva’s view, the third that the object passed below ten. On that side Rabbi Akiva treats an object in the air as placed, the Rabbis do not, and above ten all exempt. There they dispute above ten, whether throwing is derived from handing over; below ten all hold him liable, since an object in the air is like one placed. -/
namespace Talmud.ThrowingBelowOrAboveTenHandbreadths
open Catalog

def paragraph1 : List String := ["ובתוך", "עשרה", "פליגי", "והא", "מיבעיא", "בעי", "לה", "רבה", "דבעי", "רבה", "למטה", "מי'", "פליגי", "ובהא", "פליגי", "דר\"ע", "סבר", "קלוטה", "כמי", "שהונחה", "דמיא", "ורבנן", "סברי", "לא", "אמרינן", "קלוטה", "כמי", "שהונחה", "דמיא", "אבל", "למעלה", "מי'", "דברי", "הכל", "פטור", "ודכ\"ע", "לא", "ילפינן", "זורק", "ממושיט"]
def paragraph2 : List String := ["או", "דילמא", "למעלה", "מי'", "פליגי", "ובהא", "פליגי", "דר\"ע", "סבר", "ילפינן", "זורק", "ממושיט", "ורבנן", "סברי", "לא", "ילפינן", "זורק", "ממושיט", "אבל", "למטה", "מי'", "דברי", "הכל", "חייב", "מאי", "טעמא", "אמרינן", "קלוטה", "כמי", "שהונחה", "דמיא"]

def words : List String := paragraph1 ++ paragraph2
abbrev liableThrow (belowTenDisputed akivaView belowTen : Bool) : Bool := if belowTenDisputed then belowTen && akivaView else belowTen || akivaView

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 5).take 3 = ["בעי", "לה", "רבה"]) else
  if p = «rabbi-akiva» then decide ((words.drop 15).take 3 = ["דר\"ע", "סבר", "קלוטה"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 21).take 5 = ["ורבנן", "סברי", "לא", "אמרינן", "קלוטה"]) ∧
    (liableThrow true true true = true ∧ liableThrow true false true = false ∧ liableThrow true true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 49).take 7 = ["ילפינן", "זורק", "ממושיט", "ורבנן", "סברי", "לא", "ילפינן"]) ∧
    (liableThrow false a true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ThrowingBelowOrAboveTenHandbreadths
