import VerifiedTalmud.Catalog
/-! 66a:2–3. He pays double, or four or five times, as at the time of the theft. The worth 100 is a sample value of the stolen animal. The number of animals is fixed as at the theft, but their value is taken as it is now, at the trial. The prices 2 and 3 are sample prices before and after. -/
namespace Talmud.LambsAsBeforeValueAsNow
open Catalog

def paragraph2 : List String := ["עד", "כאן", "לא", "פליגי", "אלא", "דמר", "סבר", "שינוי", "קונה", "ומ\"ס", "אין", "שינוי", "קונה", "אבל", "לענין", "שלומי", "כ\"ע", "כדמעיקרא", "משלם", "דקתני", "משלם", "תשלומי", "כפל", "ותשלומי", "ארבעה", "וחמשה", "כעין", "שגנב"]
def paragraph3 : List String := ["לימא", "תיהוי", "תיובתא", "דרב", "דאמר", "רב", "קרן", "כעין", "שגנב", "משלם", "תשלומי", "כפל", "ותשלומי", "ד'", "וה'", "כשעת", "העמדה", "בדין", "אמר", "רבא", "טלאים", "כדמעיקרא", "דמים", "כשל", "עכשיו"]

def words : List String := paragraph2 ++ paragraph3
abbrev fine (multiple worth : Nat) : Nat := multiple * worth
abbrev owedValue (animals priceNow : Nat) : Nat := animals * priceNow

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 31).take 3 = ["דרב", "דאמר", "רב"]) else
  if p = «rava» then decide ((words.drop 46).take 3 = ["אמר", "רבא", "טלאים"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     (words.drop 20).take 8 = ["משלם", "תשלומי", "כפל", "ותשלומי", "ארבעה", "וחמשה", "כעין", "שגנב"]) ∧
    (fine 2 100 = 200 ∧ fine 4 100 = 400 ∧ fine 5 100 = 500) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     (words.drop 48).take 5 = ["טלאים", "כדמעיקרא", "דמים", "כשל", "עכשיו"]) ∧
    (owedValue 4 2 = 8 ∧ owedValue 4 3 = 12) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LambsAsBeforeValueAsNow
