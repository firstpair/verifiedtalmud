import VerifiedTalmud.Catalog
/-! 73b:9–11. Separate the applicability of the vow from the availability of the offering. The weaker exclusion leaves precisely one extra possibility, a binding vow without its offering. Even restricting attention to the two cases with no offering, the weaker test cannot tell whether the vow is binding. The stronger test resolves the ambiguity. -/
namespace Talmud.AkivaAndTheTwoNaziriteExclusions
open Catalog

def paragraph9 : List String := ["אם", "כן", "מה", "תלמוד", "לאמר", "עולה", "עולה", "פרט", "לנזירות", "דברי", "ר'", "יוסי", "הגלילי", "רבי", "עקיבא", "אומר", "אשר", "יקריבו", "לה'", "לעולה", "אין", "לי", "אלא", "עולה", "בלבד"]
def paragraph10 : List String := ["והאי", "פרט", "לנזירות", "מהכא", "נפקא", "מהתם", "נפקא", "(במדבר", "ו,", "ב)", "דבר", "אל", "בני", "ישראל", "ואמרת", "אליהם", "איש", "כי", "יפליא", "לנדור", "נדר", "נזיר", "להזיר", "בני", "ישראל", "נודרין", "ואין", "העובדי", "כוכבים", "נודרים"]
def paragraph11 : List String := ["אי", "מהתם", "הוה", "אמינא", "קרבן", "הוא", "דלא", "לייתי", "אבל", "נזירות", "חלה", "עלייהו", "קמ\"ל"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
def excluded (_vow offering : Bool) := !offering
def stronger (vow offering : Bool) := !vow && !offering

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 13).take 2 = ["רבי", "עקיבא"]) else
  if p = «rabbi-yose-hagelili» then decide ((words.drop 11).take 2 = ["יוסי", "הגלילי"]) else
  false

theorem textualCase (v o : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 7).take 2 = ["פרט", "לנזירות"] ∧
     (words.drop 59).take 8 = ["קרבן", "הוא", "דלא", "לייתי", "אבל", "נזירות", "חלה", "עלייהו"]) ∧
    (excluded v o ≠ stronger v o ↔ v = true ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases o <;> decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 48).take 7 = ["בני", "ישראל", "נודרין", "ואין", "העובדי", "כוכבים", "נודרים"] ∧
     (words.drop 63).take 4 = ["אבל", "נזירות", "חלה", "עלייהו"]) ∧
    (stronger true false ≠ stronger false false ∧ ¬ ∃ f : Bool → Bool, ∀ v, f (excluded v false) = v) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide,?_⟩; rintro ⟨f,h⟩; have e := (h false).symm.trans (h true); contradiction

end Talmud.AkivaAndTheTwoNaziriteExclusions
