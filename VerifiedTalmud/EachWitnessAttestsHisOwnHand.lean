import VerifiedTalmud.Catalog
/-! 20b:7. The flags mark that each witness attests only his own signature and Rabbi’s view. Then Rabbi requires a third. A person is believed to say “this is my handwriting”; no third witness is needed. -/
namespace Talmud.EachWitnessAttestsHisOwnHand
open Catalog

def words : List String := ["מתני׳", "זה", "אומר", "כתב", "ידי", "וזה", "כתב", "ידו", "של", "חבירי", "וזה", "אומר", "זה", "כתב", "ידי", "וזה", "כתב", "ידו", "של", "חבירי", "הרי", "אלו", "נאמנין", "זה", "אומר", "זה", "כתב", "ידי", "וזה", "אומר", "זה", "כתב", "ידי", "צריכין", "לצרף", "עמהם", "אחר", "דברי", "רבי", "וחכמים", "אומרים", "אינם", "צריכין", "לצרף", "עמהן", "אחר", "אלא", "נאמן", "אדם", "לומר", "זה", "כתב", "ידי:"]

abbrev needsAnother (eachOwnOnly rabbiView : Bool) : Bool := eachOwnOnly && rabbiView

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 37).take 2 = ["דברי", "רבי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 33).take 6 = ["צריכין", "לצרף", "עמהם", "אחר", "דברי", "רבי"]) ∧
    (needsAnother true r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 46).take 6 = ["אלא", "נאמן", "אדם", "לומר", "זה", "כתב"]) ∧
    (needsAnother e false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.EachWitnessAttestsHisOwnHand
