import VerifiedTalmud.Catalog
/-! 94b:11. Ravina imagines Hezekiah declining the prospect of Sennacherib’s defeat together with the fear of his arrival. In an illustrative preference model, a gain attractive without fear but declined with it lies strictly above zero and no higher than the burden of fear. In that model, when fear matches or exceeds the benefit, the added gain must strictly exceed the gap to reverse the decision. No numerical values are stated in the narrative. -/
namespace Talmud.RavinaAndTheFearOfSennacherib
open Catalog

def words : List String := ["אחרי", "הדברים", "והאמת", "(אחר", "מאי)", "אמר", "רבינא", "לאחר", "שקפץ", "הקב\"ה", "ונשבע", "ואמר", "אי", "אמינא", "ליה", "לחזקיה", "מייתינא", "ליה", "לסנחריב", "ומסרנא", "ליה", "בידך", "השתא", "אמר", "לא", "הוא", "בעינא", "ולא", "ביעתותיה", "בעינא"]

def accepts (gain fear : Nat) := fear < gain

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 6).take 1 = ["רבינא"]) else
  if p = «hezekiah» then decide ((words.drop 15).take 1 = ["לחזקיה"]) else
  if p = «sennacherib» then decide ((words.drop 18).take 1 = ["לסנחריב"]) else
  false

theorem textualCase (g f : Nat) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «hezekiah» = true ∧
     inPassage «sennacherib» = true ∧
     (words.drop 19).take 3 = ["ומסרנא", "ליה", "בידך"] ∧
     (words.drop 24).take 6 = ["לא", "הוא", "בעינא", "ולא", "ביעתותיה", "בעינא"]) ∧
    ((accepts g 0 ∧ ¬ accepts g f) ↔ 0 < g ∧ g ≤ f) := by
  refine ⟨by decide, ?_⟩
  unfold accepts
  omega

theorem consequence (g a f : Nat) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «hezekiah» = true ∧
     inPassage «sennacherib» = true ∧
     (words.drop 12).take 4 = ["אי", "אמינא", "ליה", "לחזקיה"] ∧
     (words.drop 24).take 6 = ["לא", "הוא", "בעינא", "ולא", "ביעתותיה", "בעינא"]) ∧
    (g ≤ f → (accepts (g+a) f ↔ f-g < a)) := by
  refine ⟨by decide, ?_⟩
  unfold accepts
  omega

end Talmud.RavinaAndTheFearOfSennacherib
