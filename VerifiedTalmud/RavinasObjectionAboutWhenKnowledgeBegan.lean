import VerifiedTalmud.Catalog
/-! 18a:7. Identify Adda from the preceding exchange with Adda bar Matna. Leave Ravina unnumbered. The objection reads discovery as the first awareness. Compare times on a discrete scale. The incompatibility concerns the first moment of knowledge, not the possibility of later confirmation. -/
namespace Talmud.RavinasObjectionAboutWhenKnowledgeBegan
open Catalog

def words : List String := ["אמר", "ליה", "רבינא", "לרב", "אדא", "מי", "מצית", "לאוקמה", "לההיא", "בשלא", "סמוך", "לוסתה", "ואפרישה", "והא", "נמצא", "קתני", "ונמצא", "לבתר", "הכי", "משמע", "ואי", "אפרישה", "מעיקרא", "כי", "פריש", "ליה", "מעיקרא", "הויא", "ליה", "ידיעה"]

abbrev addressed := «rav-adda-b-matna»
abbrev compatible (withdrawal finding firstKnowledge : Nat) := withdrawal < finding ∧ firstKnowledge = finding

def inPassage (p : Person) : Bool :=
  if p = «rav-adda-b-matna» then decide ((words.drop 3).take 2 = ["לרב", "אדא"]) else
  false

theorem textualCase (w f : Nat) :
    (inPassage «rav-adda-b-matna» = true ∧
     (words.drop 0).take 5 = ["אמר", "ליה", "רבינא", "לרב", "אדא"] ∧
     (words.drop 13).take 7 = ["והא", "נמצא", "קתני", "ונמצא", "לבתר", "הכי", "משמע"]) ∧
    (addressed = «rav-adda-b-matna» ∧ ¬ compatible w f w) := by
  refine ⟨by decide, ?_⟩
  constructor
  · decide
  · unfold compatible
    omega

theorem consequence (w f k : Nat) :
    (inPassage «rav-adda-b-matna» = true ∧
     (words.drop 22).take 8 = ["מעיקרא", "כי", "פריש", "ליה", "מעיקרא", "הויא", "ליה", "ידיעה"]) ∧
    (compatible w f k → w + 1 ≤ k) := by
  refine ⟨by decide, ?_⟩
  unfold compatible
  omega

end Talmud.RavinasObjectionAboutWhenKnowledgeBegan
