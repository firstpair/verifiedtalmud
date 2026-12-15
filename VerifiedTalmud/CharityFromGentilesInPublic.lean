import VerifiedTalmud.Catalog
/-! 26b:19–20. Those who take charity from gentiles in public, when they could have been sustained privately, are disqualified as witnesses. The first flag marks taking in public, the second the ability to be sustained in private. In private he is not disqualified, nor in public when he has no other way to live. -/
namespace Talmud.CharityFromGentilesInPublic
open Catalog

def paragraph19 : List String := ["אמר", "רב", "נחמן", "אוכלי", "דבר", "אחר", "פסולין", "לעדות"]
def paragraph20 : List String := ["הני", "מילי", "בפרהסיא", "אבל", "בצינעה", "לא", "ובפרהסיא", "נמי", "לא", "אמרן", "אלא", "דאפשר", "ליה", "לאיתזוני", "בצינעה", "וקא", "מבזי", "נפשיה", "בפרהסיא", "אבל", "לא", "אפשר", "ליה", "חיותיה", "הוא"]

def words : List String := paragraph19 ++ paragraph20
abbrev disqualified (inPublic couldPrivately : Bool) : Bool := inPublic && couldPrivately

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 0).take 3 = ["אמר", "רב", "נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 3).take 5 = ["אוכלי", "דבר", "אחר", "פסולין", "לעדות"]) ∧
    (disqualified true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 8).take 6 = ["הני", "מילי", "בפרהסיא", "אבל", "בצינעה", "לא"]) ∧
    (disqualified false c = false ∧ disqualified true false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CharityFromGentilesInPublic
