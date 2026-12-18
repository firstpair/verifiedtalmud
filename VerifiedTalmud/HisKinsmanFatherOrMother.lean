import VerifiedTalmud.Catalog
/-! 109b:4. Leviticus 18:12 uses it of the father. Leviticus 18:13 uses it of the mother; both readings are open. -/
namespace Talmud.HisKinsmanFatherOrMother
open Catalog

def words : List String := ["וממאי", "דשארו", "זה", "האב", "דכתיב", "(ויקרא", "יח,", "יב)", "שאר", "אביך", "הוא", "אימא", "שארו", "זו", "האם", "דכתיב", "(ויקרא", "יח,", "יג)", "שאר", "אמך", "היא"]

abbrev readings2489 : List String := ["father","mother"]

theorem textualCase  :
    ((words.drop 0).take 11 = ["וממאי", "דשארו", "זה", "האב", "דכתיב", "(ויקרא", "יח,", "יב)", "שאר", "אביך", "הוא"]) ∧
    (readings2489.head? = some "father") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 11 = ["אימא", "שארו", "זו", "האם", "דכתיב", "(ויקרא", "יח,", "יג)", "שאר", "אמך", "היא"]) ∧
    (readings2489.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HisKinsmanFatherOrMother
