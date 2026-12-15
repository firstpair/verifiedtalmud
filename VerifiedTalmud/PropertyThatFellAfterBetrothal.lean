import VerifiedTalmud.Catalog
/-! 78a:7–8. It is uncertain whether it fell by her right or his, so initially she may not sell, but if she sold or gave it the transaction stands. The flags mark a completed sale and property that fell before betrothal. Rabbi Yehuda said the Sages said before Rabban Gamliel; the dilemma is whether his objection concerns the initial sale or one already done. The model marks the latter clause only, where a completed sale stands. -/
namespace Talmud.PropertyThatFellAfterBetrothal
open Catalog

def paragraph7 : List String := ["אם", "בזכותו", "נפלו", "כי", "מכרה", "ונתנה", "אמאי", "קיים", "אלא", "רישא", "ודאי", "בזכותה", "נפלו", "סיפא", "אימר", "בזכותה", "אימר", "בזכותו", "לכתחלה", "לא", "תמכור", "אם", "מכרה", "ונתנה", "קיים:"]
def paragraph8 : List String := ["א\"ר", "יהודה", "אמרו", "לפני", "ר\"ג:", "איבעיא", "להו", "רבי", "יהודה", "אלכתחלה", "או", "אדיעבד"]

def words : List String := paragraph7 ++ paragraph8
abbrev valid (soldAlready : Bool) : Bool := soldAlready
abbrev mayInitially (beforeBetrothal : Bool) : Bool := beforeBetrothal

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 25).take 2 = ["א\"ר", "יהודה"]) else
  if p = «rabban-gamliel» then decide ((words.drop 26).take 3 = ["יהודה", "אמרו", "לפני"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 18).take 6 = ["לכתחלה", "לא", "תמכור", "אם", "מכרה", "ונתנה"]) ∧
    (valid true = true ∧ mayInitially false = false ∧ valid s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 30).take 7 = ["איבעיא", "להו", "רבי", "יהודה", "אלכתחלה", "או", "אדיעבד"]) ∧
    (mayInitially true = true ∧ valid false = false ∧ mayInitially b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.PropertyThatFellAfterBetrothal
