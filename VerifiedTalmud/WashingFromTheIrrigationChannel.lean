import VerifiedTalmud.Catalog
/-! 107a:2–3. The first flag marks water that comes by human force, the second a vessel perforated enough to let liquid in. The channel’s water does not come by human force, so it is invalid; near the bucket it is valid. Such a vessel is no longer a vessel for washing hands, whatever the force. -/
namespace Talmud.WashingFromTheIrrigationChannel
open Catalog

def paragraph2 : List String := ["אמר", "רב", "פפא", "האי", "אריתא", "דדלאי", "אין", "נוטלין", "ממנו", "לידים", "דלא", "אתו", "מכח", "גברא", "ואי", "מיקרב", "לגבי", "דולא", "דקאתו", "מכח", "גברא", "נוטלין", "ממנו", "לידים"]
def paragraph3 : List String := ["ואי", "בזיע", "דולא", "בכונס", "משקה", "מילף", "ליופי", "ומטביל", "בה", "את", "הידים", "ואמר", "רבא", "כלי", "שניקב", "בכונס", "משקה", "אין", "נוטלין", "ממנו", "לידים"]

def words : List String := paragraph2 ++ paragraph3
abbrev validForHands (humanForce perforated : Bool) : Bool := humanForce && !perforated

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 2 = ["רב", "פפא"]) else
  if p = «rava» then decide ((words.drop 36).take 1 = ["רבא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 8 = ["אין", "נוטלין", "ממנו", "לידים", "דלא", "אתו", "מכח", "גברא"]) ∧
    (validForHands false p = false ∧ validForHands true false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 37).take 8 = ["כלי", "שניקב", "בכונס", "משקה", "אין", "נוטלין", "ממנו", "לידים"]) ∧
    (validForHands h true = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.WashingFromTheIrrigationChannel
