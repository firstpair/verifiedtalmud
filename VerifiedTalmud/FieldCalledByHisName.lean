import VerifiedTalmud.Catalog
/-! 56a:3–4. The flags record whether a place counts as one domain for each purpose. Rabbi Marinus explains: whatever is called by the owner’s name. Rav Pappa gives an example. -/
namespace Talmud.FieldCalledByHisName
open Catalog

def paragraph3 : List String := ["ואזדא", "רבא", "לטעמיה", "דאמר", "רבא", "רשות", "שבת", "כרשות", "גיטין", "דמי"]
def paragraph4 : List String := ["אין", "שם", "לא", "מצר", "ולא", "חצב", "מאי", "פירש", "רבי", "מרינוס", "משמו", "כל", "שנקראת", "על", "שמו", "היכי", "דמי", "אמר", "רב", "פפא", "דקרו", "ליה", "בי", "גרגותא", "דפלניא"]

def words : List String := paragraph3 ++ paragraph4
abbrev sameDomain (forShabbat forDivorce : Bool) := forShabbat == forDivorce
abbrev acquired (hasBoundary calledByHisName : Bool) := hasBoundary || calledByHisName

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rebbi-marinus» then decide ((words.drop 18).take 2 = ["רבי", "מרינוס"]) else
  if p = «rav-pappa» then decide ((words.drop 28).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rebbi-marinus» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 5).take 5 = ["רשות", "שבת", "כרשות", "גיטין", "דמי"]) ∧
    (sameDomain a b = true ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (n : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rebbi-marinus» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 21).take 4 = ["כל", "שנקראת", "על", "שמו"]) ∧
    (acquired false n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.FieldCalledByHisName
