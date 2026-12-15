import VerifiedTalmud.Catalog
/-! 89a:8–10. Ulla: not a mere echo, but lamps burning and beds spread and people coming and going saying she is betrothed. The flags mark lamps and beds. Levi (taken as Levi ben Sisi) teaches the same with women spinning by lamplight and rejoicing with her. The flag marks beds spread. -/
namespace Talmud.UllaAndLeviOnARumorOfBetrothal
open Catalog

def paragraph8 : List String := ["אמר", "עולא", "לא", "ששמעו", "קול", "הברה", "אלא", "כדי", "שיהו", "נרות", "דולקות", "ומטות", "מוצעות", "ובני", "אדם", "נכנסין", "ויוצאין", "ואומרים", "פלונית", "מתקדשת", "היום"]
def paragraph9 : List String := ["מתקדשת", "ודלמא", "לא", "אקדשה", "אימא", "פלונית", "נתקדשה", "היום"]
def paragraph10 : List String := ["וכן", "תני", "לוי", "לא", "שישמעו", "קול", "הברה", "אלא", "כדי", "שיהו", "נרות", "דולקות", "ומטות", "מוצעות", "ונשים", "טוות", "לאור", "הנר", "ושמחות", "לה", "ואומרות", "פלונית", "מתקדשת", "היום", "מתקדשת", "ודלמא", "לא", "אקדשה", "א\"ר", "פפא", "אימא", "פלונית", "נתקדשה", "היום"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev validRumor (p : Person) (lamps beds : Bool) : Bool := decide (p = «ulla» ∨ p = «levi-b-sisi») && lamps && beds

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 2 = ["אמר", "עולא"]) else
  if p = «levi-b-sisi» then decide ((words.drop 30).take 2 = ["תני", "לוי"]) else
  false

theorem textualCase (l b : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 2).take 11 = ["לא", "ששמעו", "קול", "הברה", "אלא", "כדי", "שיהו", "נרות", "דולקות", "ומטות", "מוצעות"]) ∧
    (validRumor «ulla» l b = (l && b)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 43).take 6 = ["ונשים", "טוות", "לאור", "הנר", "ושמחות", "לה"]) ∧
    (validRumor «levi-b-sisi» true b = b ∧ validRumor «levi-b-sisi» false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.UllaAndLeviOnARumorOfBetrothal
