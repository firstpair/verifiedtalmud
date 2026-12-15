import VerifiedTalmud.Catalog
/-! 45b:5–6. The first flag marks a woman whose betrothal holds for other men, the second a gentile or slave father. Betrothal never takes effect with a gentile or slave, so his child is not a mamzer. A half-slave half-free man with a married woman: her betrothal holds for others and his free half acts, so the child is a mamzer. Rav Yehuda is Rav Yehuda bar Yeḥezkel. -/
namespace Talmud.HalfFreeManAndTheMarriedWoman
open Catalog

def paragraph5 : List String := ["ומאן", "דמכשר", "סבר", "מה", "אשת", "אב", "דלדידיה", "לא", "תפסי", "בה", "קדושין", "לאחריני", "תפסי", "בה", "קדושין", "לאפוקי", "עובד", "כוכבים", "ועבד", "דלא", "תפסי", "בהו", "קדושין", "כלל"]
def paragraph6 : List String := ["אלא", "כי", "איתמר", "דרב", "יהודה", "כגון", "שבא", "על", "אשת", "איש", "ונמצא", "צד", "חירות", "שבו", "משתמש", "באשת", "איש"]

def words : List String := paragraph5 ++ paragraph6
abbrev mamzerByValidator (takesForOthers gentileOrSlave : Bool) : Bool := takesForOthers && !gentileOrSlave

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 28).take 1 = ["יהודה"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 15).take 9 = ["לאפוקי", "עובד", "כוכבים", "ועבד", "דלא", "תפסי", "בהו", "קדושין", "כלל"]) ∧
    (mamzerByValidator t true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 29).take 12 = ["כגון", "שבא", "על", "אשת", "איש", "ונמצא", "צד", "חירות", "שבו", "משתמש", "באשת", "איש"]) ∧
    (mamzerByValidator true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HalfFreeManAndTheMarriedWoman
