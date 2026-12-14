import VerifiedTalmud.Catalog
/-! 88b:1–2. The first flag marks certainty that the first husband died, the second relations of doubtful status; she married one of her own witnesses, who is certain, so he brings no such offering. Relying only on a witness, she is not certain (first flag false) while her relations are in doubt (second flag true), so she would be liable; the answer is that she says “it is clear to me”. Rabbi Menaḥem son of Rabbi Yosei is cited in the same paragraph. -/
namespace Talmud.RemarriedToHerOwnWitness
open Catalog

def paragraph1 : List String := ["והבא", "עליה", "באשם", "תלוי", "קאי", "אמר", "רב", "ששת", "כגון", "שניסת", "לאחד", "מעדיה"]
def paragraph2 : List String := ["היא", "גופה", "באשם", "תלוי", "קיימא", "באומרת", "ברי", "לי", "אי", "הכי", "מאי", "למימרא", "אפי'", "רבי", "מנחם", "ברבי", "יוסי", "לא", "קאמר", "אלא", "כשבאו", "עדים", "ואח\"כ", "ניסת", "אבל", "ניסת", "ואח\"כ", "באו", "עדים", "לא", "אמר"]

def words : List String := paragraph1 ++ paragraph2
abbrev uncertainGuiltOffering (certainOfDeath relationsInDoubt : Bool) := relationsInDoubt && !certainOfDeath

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 5).take 3 = ["אמר", "רב", "ששת"]) else
  if p = «rabbi-menahem-b-r-yose» then decide ((words.drop 25).take 4 = ["רבי", "מנחם", "ברבי", "יוסי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-menahem-b-r-yose» = true ∧
     (words.drop 8).take 4 = ["כגון", "שניסת", "לאחד", "מעדיה"]) ∧
    (uncertainGuiltOffering true d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-menahem-b-r-yose» = true ∧
     (words.drop 12).take 5 = ["היא", "גופה", "באשם", "תלוי", "קיימא"]) ∧
    (uncertainGuiltOffering false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RemarriedToHerOwnWitness
