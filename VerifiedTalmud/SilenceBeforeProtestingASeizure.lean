import VerifiedTalmud.Catalog
/-! 6a:10–12. Compare uninterrupted silence with immediate protest before the court. True denotes treating silence as an admission. Model the suggestion that the party initially relied on the court’s observation. Neither interpretation is chosen. -/
namespace Talmud.SilenceBeforeProtestingASeizure
open Catalog

def paragraph10 : List String := ["בעי", "ר'", "זירא", "תקפה", "אחד", "בפנינו", "מהו"]
def paragraph11 : List String := ["היכי", "דמי", "אי", "דשתיק", "אודויי", "אודי", "ליה", "ואי", "דקא", "צווח", "מאי", "הוה", "ליה", "למעבד"]
def paragraph12 : List String := ["לא", "צריכא", "דשתיק", "מעיקרא", "והדר", "צווח", "מאי", "מדאשתיק", "אודויי", "אודי", "ליה", "או", "דלמא", "כיון", "דקא", "צווח", "השתא", "איגלאי", "מילתא", "דהאי", "דשתיק", "מעיקרא", "סבר", "הא", "קא", "חזו", "ליה", "רבנן"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev admission (creditLater immediate later : Bool) := !immediate && !(creditLater && later)

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 2 = ["ר'", "זירא"]) else
  false

theorem textualCase (c l : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 0).take 7 = ["בעי", "ר'", "זירא", "תקפה", "אחד", "בפנינו", "מהו"] ∧
     (words.drop 9).take 12 = ["אי", "דשתיק", "אודויי", "אודי", "ליה", "ואי", "דקא", "צווח", "מאי", "הוה", "ליה", "למעבד"]) ∧
    (admission c false false = true ∧ admission c true l = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases l <;> decide

theorem consequence (i l : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 23).take 4 = ["דשתיק", "מעיקרא", "והדר", "צווח"] ∧
     (words.drop 43).take 6 = ["סבר", "הא", "קא", "חזו", "ליה", "רבנן"]) ∧
    (admission true i l ≠ admission false i l ↔ i = false ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases l <;> decide

end Talmud.SilenceBeforeProtestingASeizure
