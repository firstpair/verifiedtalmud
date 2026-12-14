import VerifiedTalmud.Catalog
/-! 12b:1–2. The first flag says the statement matches the received ruling, the second that he gave a reason. Rav Ashi grants it is not proof of prophecy and says it shows wisdom; the Gemara objects that he may be like a blind man at a window, giving no reason. Only when it both matches the halakha and comes with a reason. -/
namespace Talmud.LikeABlindManAtAWindow
open Catalog

def paragraph1 : List String := ["משמיה", "דר'", "עקיבא", "בר", "יוסף", "כוותיה", "אמר", "רב", "אשי", "ומאי", "קושיא", "דלמא", "להא", "מילתא", "בר", "מזליה", "הוא"]
def paragraph2 : List String := ["אלא", "אמר", "רב", "אשי", "תדע", "דאמר", "גברא", "רבה", "מילתא", "ומתאמרא", "הלכה", "למשה", "מסיני", "כוותיה", "ודלמא", "כסומא", "בארובה", "ולאו", "טעם", "יהיב"]

def words : List String := paragraph1 ++ paragraph2
abbrev provesWisdom (matchesHalakha gaveReason : Bool) : Bool := matchesHalakha && gaveReason

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 2).take 3 = ["עקיבא", "בר", "יוסף"]) else
  if p = «rav-ashi» then decide ((words.drop 7).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 11).take 6 = ["דלמא", "להא", "מילתא", "בר", "מזליה", "הוא"]) ∧
    (provesWisdom true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 31).take 3 = ["ודלמא", "כסומא", "בארובה"]) ∧
    (provesWisdom a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.LikeABlindManAtAWindow
