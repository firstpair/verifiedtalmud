import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 48b:28. The patronymic distinguishes this Mar Zutra from others. The speaker block begins after the two introductory words. The address to Ravina is followed by the opening of a challenge. The Hebrew question continues beyond this fragment and the Ravina namesakes remain unresolved. -/
namespace Talmud.ZutraBeginsAQuestionToRavina
open Catalog

def words : List String := ["אמר", "ליה", "מר", "זוטרא", "בריה", "דרב", "מרי", "לרבינא", "ולא"]

abbrev speaker := (words.drop 2).take 5

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra-b-rav-mari» then decide ((words.drop 2).take 5 = ["מר", "זוטרא", "בריה", "דרב", "מרי"]) else
  false

theorem textualCase  :
    (inPassage «mar-zutra-b-rav-mari» = true ∧
     (words.drop 0).take 7 = ["אמר", "ליה", "מר", "זוטרא", "בריה", "דרב", "מרי"]) ∧
    (speaker.take 2 = ["מר","זוטרא"] ∧ speaker.drop 2 = ["בריה","דרב","מרי"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «mar-zutra-b-rav-mari» = true ∧
     (words.drop 7).take 2 = ["לרבינא", "ולא"]) ∧
    (words.drop 7 = ["לרבינא","ולא"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ZutraBeginsAQuestionToRavina
