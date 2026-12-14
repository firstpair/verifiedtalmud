import VerifiedTalmud.Catalog
/-! 22b:3–4. Item codes: 0 the woman, 1 the trough, 2 the dough. The woman and trough are impure for seven days while the dough stays pure. The first flag marks an impure vessel; the second marks a vessel that separates its contents from immersion. An impure vessel does not separate, so the contents share its state. -/
namespace Talmud.KneadingTroughOfAnUnlearnedWoman
open Catalog

def paragraph3 : List String := ["תניא", "א\"ר", "יהושע", "בושני", "מדבריכם", "ב\"ש", "אפשר", "אשה", "לשה", "בעריבה", "אשה", "ועריבה", "טמאין", "שבעה", "ובצק", "טהור", "לוגין", "מלא", "משקין", "[לוגין]", "טמא", "טומאת", "שבעה", "ומשקין", "טהורין"]
def paragraph4 : List String := ["נטפל", "לו", "תלמיד", "אחד", "מתלמידי", "ב\"ש", "אמר", "לו", "אומר", "לך", "טעמן", "של", "ב\"ש", "אמר", "לו", "אמור", "אמר", "לו", "כלי", "טמא", "חוצץ", "או", "אינו", "חוצץ", "א\"ל", "אינו", "חוצץ", "כלי", "של", "עם", "הארץ", "טמא", "או", "טהור", "אמר", "לו", "טמא", "ואם", "אתה", "אומר", "לו", "טמא", "כלום", "משגיח", "עליך", "ולא", "עוד", "אלא", "שאם", "אתה", "אומר", "לו", "טמא", "אומר", "לך", "שלי", "טהור", "ושלך", "טמא"]

def words : List String := paragraph3 ++ paragraph4
abbrev impureDays (item : Nat) : Nat := if item == 2 then 0 else 7
abbrev contentsImpure (vesselImpure separates : Bool) : Bool := vesselImpure && !separates

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 2).take 1 = ["יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 10).take 6 = ["אשה", "ועריבה", "טמאין", "שבעה", "ובצק", "טהור"]) ∧
    (impureDays 0 = 7 ∧ impureDays 1 = 7 ∧ impureDays 2 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 43).take 6 = ["כלי", "טמא", "חוצץ", "או", "אינו", "חוצץ"]) ∧
    (contentsImpure true s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.KneadingTroughOfAnUnlearnedWoman
