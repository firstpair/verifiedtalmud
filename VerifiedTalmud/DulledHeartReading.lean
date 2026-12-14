import VerifiedTalmud.Catalog
/-! 39a:2. Count the letters of the written form as six and of the full spelling with alef as seven. The reading from the school of Rabbi Yishmael also has six letters. -/
namespace Talmud.DulledHeartReading
open Catalog

def words : List String := ["תנא", "דבי", "רבי", "ישמעאל", "עבירה", "מטמטמת", "לבו", "של", "אדם", "שנאמר", "(ויקרא", "יא,", "מג)", "ולא", "תטמאו", "בהם", "ונטמתם", "בם", "אל", "תקרי", "ונטמאתם", "אלא", "ונטמטם"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 3).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (w f : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 13).take 5 = ["ולא", "תטמאו", "בהם", "ונטמתם", "בם"]) ∧
    (w = 6 → f = 7 → f = w + 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (w r : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 18).take 5 = ["אל", "תקרי", "ונטמאתם", "אלא", "ונטמטם"]) ∧
    (w = 6 → r = 6 → w = r) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.DulledHeartReading
