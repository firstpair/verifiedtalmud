import VerifiedTalmud.Catalog
/-! 5b:21–22. The flags mark a prohibition on the ordinary person, permission on the altar, and an exception permitted to the ordinary person. Shabbat labor is forbidden to the commoner and permitted in the Temple. Shabbat was permitted to the ordinary person for circumcision, so it is not wholly forbidden to him and refutes nothing. -/
namespace Talmud.ShabbatProvesForTheAltar
open Catalog

def paragraph21 : List String := ["מר", "בריה", "דרבינא", "אמר", "משום", "דאיכא", "למימר", "שבת", "תוכיח", "שאסורה", "להדיוט", "ומותרת", "לגבוה"]
def paragraph22 : List String := ["מה", "לשבת", "שכן", "הותרה", "מכללה", "אצל", "הדיוט", "במילה"]

def words : List String := paragraph21 ++ paragraph22
abbrev refutes (forbiddenToCommoner permittedOnAltar commonerException : Bool) := forbiddenToCommoner && permittedOnAltar && !commonerException

def inPassage (p : Person) : Bool :=
  if p = «mar-b-ravina» then decide ((words.drop 0).take 3 = ["מר", "בריה", "דרבינא"]) else
  false

theorem textualCase  :
    (inPassage «mar-b-ravina» = true ∧
     (words.drop 7).take 6 = ["שבת", "תוכיח", "שאסורה", "להדיוט", "ומותרת", "לגבוה"]) ∧
    (refutes true true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «mar-b-ravina» = true ∧
     (words.drop 15).take 6 = ["שכן", "הותרה", "מכללה", "אצל", "הדיוט", "במילה"]) ∧
    (refutes true true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShabbatProvesForTheAltar
