import VerifiedTalmud.Catalog
/-! 104a:9. The number counts the years since the husband’s death; the limit is twenty-five. Rabbi Meir, in the name of Rabban Shimon ben Gamliel (taken here as the second of that name, Rabbi Meir’s contemporary), allows collection only while years remain. In twenty-five years she may give away favours from the orphans’ property equal to her marriage contract. The years elapsed and the years remaining always make up the full twenty-five while she is within the period. -/
namespace Talmud.WidowCollectsWithinTwentyFiveYears
open Catalog

def words : List String := ["מתני׳", "כל", "זמן", "שהיא", "בבית", "אביה", "גובה", "כתובתה", "לעולם", "כל", "זמן", "שהיא", "בבית", "בעלה", "גובה", "כתובתה", "עד", "עשרים", "וחמש", "שנים", "שיש", "בכ\"ה", "שנים", "שתעשה", "טובה", "כנגד", "כתובתה", "דברי", "ר'", "מאיר", "שאמר", "משום", "רשב\"ג"]

abbrev remaining (limit years : Nat) : Nat := limit - years

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 29).take 1 = ["מאיר"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 32).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase (y : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 14).take 6 = ["גובה", "כתובתה", "עד", "עשרים", "וחמש", "שנים"]) ∧
    (remaining 25 y = 0 ↔ 25 ≤ y) := by
  refine ⟨by decide, ?_⟩
  unfold remaining
  omega

theorem consequence (y : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 23).take 4 = ["שתעשה", "טובה", "כנגד", "כתובתה"]) ∧
    (y ≤ 25 → y + remaining 25 y = 25) := by
  refine ⟨by decide, ?_⟩
  unfold remaining
  omega

end Talmud.WidowCollectsWithinTwentyFiveYears
