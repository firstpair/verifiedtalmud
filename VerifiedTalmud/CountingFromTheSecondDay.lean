import VerifiedTalmud.Catalog
/-! 11a:15–17. Counting from the first day, when part of the fetus emerged, ends the impurity a day earlier for any number n of days, a stringency that becomes a leniency. She is concerned for impurity from the first day, but the count runs from the second, one day later than the stringent count. -/
namespace Talmud.CountingFromTheSecondDay
open Catalog

def paragraph15 : List String := ["א\"ל", "רבא", "מה", "דעתך", "לחומרא"]
def paragraph16 : List String := ["חומרא", "דאתי", "לידי", "קולא", "הוא", "דקא", "מטהרת", "לה", "מראשון"]
def paragraph17 : List String := ["אלא", "אמר", "רבא", "לחוש", "חוששת", "מימנא", "לא", "ממניא", "אלא", "לשני"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev endOfImpurity (countFrom days : Nat) : Nat := countFrom + days

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 14).take 4 = ["אלא", "אמר", "רבא", "לחוש"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 5).take 5 = ["חומרא", "דאתי", "לידי", "קולא", "הוא"]) ∧
    (endOfImpurity 1 n < endOfImpurity 2 n) := by
  refine ⟨by decide, ?_⟩
  unfold endOfImpurity
  omega

theorem consequence (n : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 17).take 7 = ["לחוש", "חוששת", "מימנא", "לא", "ממניא", "אלא", "לשני"]) ∧
    (endOfImpurity 2 n - endOfImpurity 1 n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold endOfImpurity
  omega

end Talmud.CountingFromTheSecondDay
