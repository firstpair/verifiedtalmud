import VerifiedTalmud.Catalog
/-! 5b:1. Put his finger in his ears. Five fingers. -/
namespace Talmud.FingersLikePegs
open Catalog

def words : List String := ["יניח", "אצבעו", "באזניו", "והיינו", "דאמר", "ר'", "אלעזר", "מפני", "מה", "אצבעותיו", "של", "אדם", "דומות", "ליתידות", "מאי", "טעמא", "אילימא", "משום", "דמחלקן", "כל", "חדא", "וחדא", "למילתיה", "עבידא", "דאמר", "מר", "זו", "זרת", "זו", "קמיצה", "זו", "אמה", "זו", "אצבע", "זה", "גודל"]

abbrev fingers3251 : List String := ["little","ring","middle","index","thumb"]

theorem textualCase  :
    ((words.drop 0).take 3 = ["יניח", "אצבעו", "באזניו"]) ∧
    (fingers3251.length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 26).take 10 = ["זו", "זרת", "זו", "קמיצה", "זו", "אמה", "זו", "אצבע", "זה", "גודל"]) ∧
    (fingers3251.getLast? = some "thumb") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FingersLikePegs
