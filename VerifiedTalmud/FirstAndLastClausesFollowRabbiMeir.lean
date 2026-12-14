import VerifiedTalmud.Catalog
/-! 105b:6–7. The first flag says the latter clause follows Rabbi Meir; the second says the middle one must too. The answer accepts the first and denies the second. The Mishnah has a first, a middle and a last clause; the middle one is the Rabbis’. -/
namespace Talmud.FirstAndLastClausesFollowRabbiMeir
open Catalog

def paragraph6 : List String := ["והא", "מדקתני", "סיפא", "שחיטתה", "ומליקתה", "מטהרת", "טריפתה", "מטומאתה", "מאן", "שמעת", "ליה", "האי", "סברא", "ר\"מ", "רישא", "וסיפא", "רבי", "מאיר", "ומציעתא", "רבנן"]
def paragraph7 : List String := ["אין", "רישא", "וסיפא", "רבי", "מאיר", "ומציעתא", "רבנן"]

def words : List String := paragraph6 ++ paragraph7
abbrev meirClauses (total middle : Nat) : Nat := total - middle
abbrev objectionHolds (sifaMeir middleMeir : Bool) := sifaMeir && middleMeir

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 16).take 3 = ["רבי", "מאיר", "ומציעתא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 3).take 5 = ["שחיטתה", "ומליקתה", "מטהרת", "טריפתה", "מטומאתה"]) ∧
    (objectionHolds true false = false ∧ objectionHolds s true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (t m : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 20).take 7 = ["אין", "רישא", "וסיפא", "רבי", "מאיר", "ומציעתא", "רבנן"]) ∧
    (t = 3 → m = 1 → meirClauses t m = 2) := by
  refine ⟨by decide, ?_⟩
  unfold meirClauses
  omega

end Talmud.FirstAndLastClausesFollowRabbiMeir
