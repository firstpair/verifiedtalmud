import VerifiedTalmud.Catalog
/-! 65a:12–14. The husband divorces by his own will and insists on his terms. Flags: the husband named the place, Rabbi Elazar’s view. Rabbi Elazar of this mishna is left unnamed, since the Tanna’s identity is not settled here. The first tanna invalidates it and Rabbi Elazar validates it, since she is divorced even against her will and only indicated a place. -/
namespace Talmud.AgentDeviatesFromTheNamedPlace
open Catalog

def paragraph12 : List String := ["האשה", "שאמרה", "התקבל", "לי", "גיטי", "במקום", "פלוני", "וקיבלו", "לה", "במקום", "אחר", "פסול", "ר'", "אלעזר", "מכשיר", "הבא", "לי", "גיטי", "ממקום", "פלוני", "והביאו", "לה", "ממקום", "אחר", "כשר:"]
def paragraph13 : List String := ["גמ׳", "ורבי", "אלעזר", "מאי", "שנא", "רישא", "דלא", "פליג", "ומאי", "שנא", "סיפא", "דפליג"]
def paragraph14 : List String := ["איהו", "דמדעתיה", "מגרש", "קפיד", "איהי", "דבעל", "כרחה", "מתגרשת", "מראה", "מקום", "היא", "לו:"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev validDeviation (husbandSpecified elazarView : Bool) : Bool := !husbandSpecified && elazarView

theorem textualCase (e : Bool) :
    ((words.drop 37).take 4 = ["איהו", "דמדעתיה", "מגרש", "קפיד"]) ∧
    (validDeviation true e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    ((words.drop 7).take 5 = ["וקיבלו", "לה", "במקום", "אחר", "פסול"]) ∧
    (validDeviation false e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.AgentDeviatesFromTheNamedPlace
