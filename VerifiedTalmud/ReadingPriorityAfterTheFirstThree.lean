import VerifiedTalmud.Catalog
/-! 60a:1. Rank only the five groups listed in Rabbi Yitzhak Nappaha’s answer. Assign each reader the earliest applicable category. The son category requires a son of a scholar appointed to communal leadership. -/
namespace Talmud.ReadingPriorityAfterTheFirstThree
open Catalog

def words : List String := ["מי", "קוראין", "לא", "הוה", "בידיה", "אתא", "ושייליה", "לרבי", "יצחק", "נפחא", "א\"ל", "אחריהן", "קוראין", "ת\"ח", "הממונין", "פרנסים", "על", "הצבור", "ואחריהן", "ת\"ח", "הראויין", "למנותם", "פרנסים", "על", "הציבור", "ואחריהן", "בני", "ת\"ח", "שאבותיהן", "ממונים", "פרנסים", "על", "הצבור", "ואחריהן", "ראשי", "כנסיות", "וכל", "אדם"]

inductive Reader where | appointed | eligible | son | head | other deriving DecidableEq
abbrev rank : Reader → Nat
  | .appointed => 1
  | .eligible => 2
  | .son => 3
  | .head => 4
  | .other => 5

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-nappaha» then decide ((words.drop 7).take 3 = ["לרבי", "יצחק", "נפחא"]) else
  false

theorem textualCase (r : Reader) :
    (inPassage «rabbi-yitzhak-nappaha» = true ∧
     (words.drop 11).take 7 = ["אחריהן", "קוראין", "ת\"ח", "הממונין", "פרנסים", "על", "הצבור"] ∧
     (words.drop 18).take 7 = ["ואחריהן", "ת\"ח", "הראויין", "למנותם", "פרנסים", "על", "הציבור"]) ∧
    (rank r < rank .eligible ↔ r = .appointed) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Reader) :
    (inPassage «rabbi-yitzhak-nappaha» = true ∧
     (words.drop 25).take 13 = ["ואחריהן", "בני", "ת\"ח", "שאבותיהן", "ממונים", "פרנסים", "על", "הצבור", "ואחריהן", "ראשי", "כנסיות", "וכל", "אדם"]) ∧
    (rank .eligible < rank r ∧ rank r < rank .head ↔ r = .son) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ReadingPriorityAfterTheFirstThree
