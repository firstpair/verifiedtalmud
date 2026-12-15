import VerifiedTalmud.Catalog
/-! 121a:21. For a lion’s den one may not testify that he died; for a pit of snakes and scorpions one may. The first flag marks Rabbi Yehuda ben Beteira’s view (left unnamed: two identical catalog entries), the second a lion’s den. Even for a pit of snakes and scorpions one may not testify, for we are concerned he may be a snake charmer. -/
namespace Talmud.PitOfSnakesAndScorpions
open Catalog

def words : List String := ["תנו", "רבנן", "נפל", "לגוב", "אריות", "אין", "מעידין", "עליו", "לחפורה", "מלאה", "נחשים", "ועקרבים", "מעידין", "עליו", "רבי", "יהודה", "בן", "בתירא", "אומר", "אף", "לחפורה", "מלאה", "נחשים", "ועקרבים", "אין", "מעידין", "עליו", "חיישינן"]

abbrev mayTestifyDeath (beteiraView lionsDen : Bool) : Bool := !beteiraView && !lionsDen

theorem textualCase (b : Bool) :
    ((words.drop 8).take 6 = ["לחפורה", "מלאה", "נחשים", "ועקרבים", "מעידין", "עליו"]) ∧
    (mayTestifyDeath false false = true ∧ mayTestifyDeath b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (l : Bool) :
    ((words.drop 19).take 8 = ["אף", "לחפורה", "מלאה", "נחשים", "ועקרבים", "אין", "מעידין", "עליו"]) ∧
    (mayTestifyDeath true l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.PitOfSnakesAndScorpions
