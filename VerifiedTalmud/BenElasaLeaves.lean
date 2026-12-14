import VerifiedTalmud.Catalog
/-! 51a:5. Count ben Elasa and his wife as the narrative does. Number the requests consecutively. The text says only that this one repeats the manner of the earlier one. -/
namespace Talmud.BenElasaLeaves
open Catalog

def words : List String := ["אמר", "ליה", "ומאי", "(ויקרא", "יח,", "יז)", "זימה", "אמר", "ליה", "עיביד", "כי", "עניינא", "קדמאה", "עבד", "ואמר", "ליה", "זו", "מה", "היא", "לא", "יכיל", "בן", "אלעשה", "למיסבל", "קם", "ונפק", "הוא", "ואינתתיה", "מתמן"]

def inPassage (p : Person) : Bool :=
  if p = «ben-elasa» then decide ((words.drop 21).take 2 = ["בן", "אלעשה"]) else
  false

theorem textualCase (h w : Nat) :
    (inPassage «ben-elasa» = true ∧
     (words.drop 24).take 5 = ["קם", "ונפק", "הוא", "ואינתתיה", "מתמן"]) ∧
    (h = 1 → w = 1 → h + w = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    (inPassage «ben-elasa» = true ∧
     (words.drop 9).take 4 = ["עיביד", "כי", "עניינא", "קדמאה"]) ∧
    (b = a + 1 → a < b ∧ b - a = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BenElasaLeaves
