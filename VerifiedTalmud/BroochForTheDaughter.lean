import VerifiedTalmud.Catalog
/-! 15a:1–2. The flags mark an act of acquisition and the duty to fulfil the words of the dead. Even after the giver’s death there is no duty to fulfil the words of the dead, so only an act of acquisition makes the gift stand. Rabbi Ya’akov is taken to be Rabbi Ya’akov ben Korshai. -/
namespace Talmud.BroochForTheDaughter
open Catalog

def paragraph1 : List String := ["כבינתי", "לבתי", "והיא", "בשנים", "עשר", "מנה", "ומתה", "וקיימו", "חכמים", "את", "דבריה", "אמר", "להם", "בני", "רוכל", "תקברם", "אמם"]
def paragraph2 : List String := ["ת\"ק", "כר\"א", "ור'", "נתן", "ור'", "יעקב", "נמי", "כר\"א", "אע\"ג", "דמית", "לא", "אמרינן", "מצוה", "לקיים", "דברי", "המת", "ויש", "אומרים", "כרבנן"]

def words : List String := paragraph1 ++ paragraph2
abbrev giftStands (actOfAcquisition mitzvaOfTheDead : Bool) : Bool := actOfAcquisition || mitzvaOfTheDead

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 20).take 1 = ["נתן"]) else
  if p = «rabbi-yaakov-b-qorshai» then decide ((words.drop 22).take 1 = ["יעקב"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbi-yaakov-b-qorshai» = true ∧
     (words.drop 7).take 4 = ["וקיימו", "חכמים", "את", "דבריה"]) ∧
    (giftStands false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbi-yaakov-b-qorshai» = true ∧
     (words.drop 27).take 6 = ["לא", "אמרינן", "מצוה", "לקיים", "דברי", "המת"]) ∧
    (giftStands a false = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.BroochForTheDaughter
