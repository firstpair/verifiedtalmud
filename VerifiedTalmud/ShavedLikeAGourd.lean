import VerifiedTalmud.Catalog
/-! 16b:1–2. For Rabbi Akiva the whole body; the flag says whether the hair is inside the nose. Nose hair. -/
namespace Talmud.ShavedLikeAGourd
open Catalog

def paragraph1 : List String := ["כדלעת", "מני", "ר\"ע", "היא", "דדריש", "ריבויי", "ומיעוטי", "דתניא", "(ויקרא", "יד,", "ט)", "והיה", "ביום", "השביעי", "יגלח", "את", "כל", "שערו", "ריבה", "את", "ראשו", "ואת", "זקנו", "ואת", "גבות", "עיניו", "מיעט", "ואת", "כל", "שערו", "יגלח", "חזר", "וריבה", "ריבה", "ומיעט", "וריבה", "ריבה", "הכל"]
def paragraph2 : List String := ["מאי", "ריבה", "ריבה", "דכוליה", "גופיה", "ומאי", "מיעט", "מיעט", "שיער", "שבתוך", "החוטם"]

def words : List String := paragraph1 ++ paragraph2
abbrev shaved2418 (noseHair : Bool) : Bool := !noseHair

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 1).take 3 = ["מני", "ר\"ע", "היא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 18).take 8 = ["ריבה", "את", "ראשו", "ואת", "זקנו", "ואת", "גבות", "עיניו"]) ∧
    (shaved2418 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 45).take 4 = ["מיעט", "שיער", "שבתוך", "החוטם"]) ∧
    (shaved2418 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShavedLikeAGourd
