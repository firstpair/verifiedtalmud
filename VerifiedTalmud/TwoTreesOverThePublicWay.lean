import VerifiedTalmud.Catalog
/-! 60a:13. Compare hypothetical requirements to trim, assuming the same rule for identical encroachments. This paragraph introduces Rabbi Yannai’s tree without giving the decision. The public objects to the other tree. Impose equal treatment as an explicit premise and ask what granting the request entails for the judge. -/
namespace Talmud.TwoTreesOverThePublicWay
open Catalog

def words : List String := ["ר'", "ינאי", "הוה", "ליה", "אילן", "הנוטה", "לרשות", "הרבים", "הוה", "ההוא", "גברא", "דהוה", "ליה", "נמי", "אילן", "הנוטה", "לרשות", "הרבים", "אתו", "בני", "רשות", "הרבים", "הוו", "קא", "מעכבי", "עילויה", "אתא", "לקמיה", "דר'", "ינאי", "א\"ל"]

abbrev sameRule1987 (judge litigant : Bool) := judge == litigant

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 0).take 2 = ["ר'", "ינאי"]) else
  false

theorem textualCase (j l : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 0).take 8 = ["ר'", "ינאי", "הוה", "ליה", "אילן", "הנוטה", "לרשות", "הרבים"]) ∧
    (sameRule1987 j l = false ↔ j ≠ l) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases l <;> decide

theorem consequence (j l : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 8).take 18 = ["הוה", "ההוא", "גברא", "דהוה", "ליה", "נמי", "אילן", "הנוטה", "לרשות", "הרבים", "אתו", "בני", "רשות", "הרבים", "הוו", "קא", "מעכבי", "עילויה"]) ∧
    ((sameRule1987 j l && l) = true ↔ j = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases l <;> decide

end Talmud.TwoTreesOverThePublicWay
