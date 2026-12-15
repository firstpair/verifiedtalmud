import VerifiedTalmud.Catalog
/-! 15a:4. Trace the two mentions, first as the object brought out and then as the surface receiving ashes. Both offices follow the same placement marker. The closing singular verb assigns the act to each participant. -/
namespace Talmud.AshesOnTheArkAndOnTheAssembly
open Catalog

def words : List String := ["מתני׳", "סדר", "תעניות", "כיצד", "מוציאין", "את", "התיבה", "לרחובה", "של", "עיר", "ונותנין", "אפר", "מקלה", "על", "גבי", "התיבה", "ובראש", "הנשיא", "ובראש", "אב", "בית", "דין", "וכל", "אחד", "ואחד", "נותן", "בראשו"]

abbrev following67 (w : String) := (words.drop (words.idxOf w + 1)).take 2

theorem textualCase  :
    ((words.drop 4).take 6 = ["מוציאין", "את", "התיבה", "לרחובה", "של", "עיר"] ∧
     (words.drop 10).take 6 = ["ונותנין", "אפר", "מקלה", "על", "גבי", "התיבה"]) ∧
    (words.count "התיבה" = 2 ∧ following67 "התיבה" = ["לרחובה","של"] ∧ following67 "גבי" = ["התיבה","ובראש"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 11 = ["ובראש", "הנשיא", "ובראש", "אב", "בית", "דין", "וכל", "אחד", "ואחד", "נותן", "בראשו"]) ∧
    (words.count "ובראש" = 2 ∧ following67 "ואחד" = ["נותן","בראשו"] ∧ words.idxOf "הנשיא" < words.idxOf "אב" ∧ words.idxOf "דין" < words.idxOf "וכל") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AshesOnTheArkAndOnTheAssembly
