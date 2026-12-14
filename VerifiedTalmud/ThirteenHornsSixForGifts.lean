import VerifiedTalmud.Catalog
/-! 23b:13. Thirteen: new shekels, old shekels, bird pairs, young birds for burnt offerings, wood, frankincense and gold for the ark cover make seven labelled horns, and the rest were for gift offerings. Six. ר"ש here is taken as Rabbi Shimon bar Yoḥai. -/
namespace Talmud.ThirteenHornsSixForGifts
open Catalog

def words : List String := ["ומי", "מצית", "אמרת", "דלית", "ליה", "נדבה", "לר\"ש", "והתני'", "שלשה", "עשר", "שופרות", "היו", "במקדש", "והיה", "כתוב", "עליהן", "תיקלין", "חדתין", "ועתיקין", "קינין", "וגוזלי", "עולה", "עצים", "ולבונה", "וזהב", "לכפרת", "וששה", "לנדבה"]

abbrev giftHorns (total labelled : Nat) : Nat := total - labelled

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 5).take 2 = ["נדבה", "לר\"ש"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 8).take 5 = ["שלשה", "עשר", "שופרות", "היו", "במקדש"]) ∧
    (7 + giftHorns 13 7 = 13) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 24).take 4 = ["וזהב", "לכפרת", "וששה", "לנדבה"]) ∧
    (giftHorns 13 7 = 6) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThirteenHornsSixForGifts
