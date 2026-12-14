import VerifiedTalmud.Catalog
/-! 35b:15. Relations: 0 his wife, 1 his son, 2 his daughter. The halakha follows Rabban Shimon ben Gamliel, taken as the second of that name, for son and daughter only. A wife is considered like her husband himself. -/
namespace Talmud.CredibleForSonAndDaughter
open Catalog

def words : List String := ["אי", "הכי", "מאי", "למימרא", "מהו", "דתימא", "ניחוש", "לחשדא", "קמ\"ל", "והלכתא", "כרשב\"ג", "ודוקא", "בנו", "ובתו", "אבל", "אשתו", "לא", "מ\"ט", "אשתו", "כגופו", "דמי"]

abbrev credible (relation : Nat) (rsbg : Bool) : Bool := rsbg && (relation == 1 || relation == 2)
abbrev likeHimself (relation : Nat) (married : Bool) : Bool := married && relation == 0

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 10).take 1 = ["כרשב\"ג"]) else
  false

theorem textualCase  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 11).take 6 = ["ודוקא", "בנו", "ובתו", "אבל", "אשתו", "לא"]) ∧
    (credible 1 true = true ∧ credible 2 true = true ∧ credible 0 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 18).take 3 = ["אשתו", "כגופו", "דמי"]) ∧
    (likeHimself 0 true = true ∧ likeHimself 1 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CredibleForSonAndDaughter
