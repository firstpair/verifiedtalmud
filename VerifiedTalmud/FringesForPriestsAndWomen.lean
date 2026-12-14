import VerifiedTalmud.Catalog
/-! 43a:15–16. The baraita lists six groups; Rabbi Shimon exempts women, since fringes are a positive time-bound commandment, leaving five. Plain ר"ש in a baraita is taken as Rabbi Shimon bar Yoḥai. The flags mark whether priests, Levites and Israelites are obligated. If all three were exempt nobody would remain obligated, so their inclusion seems needless (the answer follows in 43a:17). -/
namespace Talmud.FringesForPriestsAndWomen
open Catalog

def paragraph15 : List String := ["ת\"ר", "הכל", "חייבין", "בציצית", "כהנים", "לוים", "וישראלים", "גרים", "נשים", "ועבדים", "ר\"ש", "פוטר", "בנשים", "מפני", "שמצות", "עשה", "שהזמן", "גרמא", "הוא", "וכל", "מצות", "עשה", "שהזמן", "גרמא", "נשים", "פטורות"]
def paragraph16 : List String := ["אמר", "מר", "הכל", "חייבין", "בציצית", "כהנים", "לוים", "וישראלים", "פשיטא", "דאי", "כהנים", "לוים", "וישראלים", "פטירי", "מאן", "ליחייב"]

def words : List String := paragraph15 ++ paragraph16
abbrev obligated (listed exempt : Nat) : Nat := listed - exempt
abbrev anyoneObligated (priests levites israelites : Bool) : Bool := priests || levites || israelites

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 10).take 3 = ["ר\"ש", "פוטר", "בנשים"]) else
  false

theorem textualCase (l e : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 4).take 6 = ["כהנים", "לוים", "וישראלים", "גרים", "נשים", "ועבדים"]) ∧
    (l = 6 → e = 1 → obligated l e = 5) := by
  refine ⟨by decide, ?_⟩
  unfold obligated
  omega

theorem consequence (l i : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 34).take 6 = ["פשיטא", "דאי", "כהנים", "לוים", "וישראלים", "פטירי"]) ∧
    (anyoneObligated false false false = false ∧ anyoneObligated true l i = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases i <;> decide

end Talmud.FringesForPriestsAndWomen
