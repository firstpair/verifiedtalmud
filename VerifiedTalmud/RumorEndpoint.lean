import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RumorEndpoint
open Catalog
set_option autoImplicit false

def unresolved (speaker : Person) (identified links : Nat) (abroad : Prop) :=
  speaker = «rav» ∧ 0 < links ∧ links ≤ identified ∧ abroad

def testimony (identified links : Nat) (witnesses : Prop) :=
  links ≤ identified ∧ witnesses

def attribution13 : List String := ["א\"ר", "אבא", "אמר", "רב", "הונא", "אמר", "רב", "לא", "ששמעו", "קול", "הברה", "אלא", "כדי", "שיאמרו", "פלוני", "מהיכן", "שמע", "מפלוני", "ופלוני", "מפלו'", "ובודקין", "והולכין", "עד", "שמגיעין", "לדבר", "הברור"]
def attribution14 : List String := ["דבר", "הברור", "עדות", "מעלייתא", "הוא", "אלא", "כי", "אתא", "רב", "שמואל", "בר", "יהודה", "א\"ר", "אבא", "אמר", "רב", "הונא", "אמר", "רב", "לא", "ששמעו", "קול", "הברה", "אלא", "כדי", "שיאמרו", "פלוני", "מהיכן", "שמע", "מפלוני", "ופלוני", "מפלוני", "והלכו", "להם", "למדינת", "הים"]

def participant (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((attribution13.drop 0).take 2 = ["א\"ר", "אבא"]) else
  if p = «rav-huna» then decide ((attribution13.drop 3).take 2 = ["רב", "הונא"]) else
  if p = «rav-shmuel-b-yehudah» then decide ((attribution14.drop 8).take 4 = ["רב", "שמואל", "בר", "יהודה"]) else
  false

theorem distinguish (i n : Nat) (abroad witnesses : Prop)
    (h : unresolved «rav» i n abroad) (x : abroad → ¬witnesses) :
    (participant «rabbi-abba» = true ∧
     participant «rav-huna» = true ∧
     participant «rav-shmuel-b-yehudah» = true) ∧
    (¬testimony i n witnesses ∧ ¬unresolved «rav» i (i+1) abroad) := by
  refine ⟨by decide, ?_⟩
  unfold unresolved testimony at *
  grind

theorem frontier (i n : Nat) (abroad : Prop) :
    (participant «rabbi-abba» = true ∧
     participant «rav-huna» = true ∧
     participant «rav-shmuel-b-yehudah» = true) ∧
    ((unresolved «rav» i n abroad ∧ ¬unresolved «rav» i (n+1) abroad) ↔
    0 < n ∧ n = i ∧ abroad) := by
  refine ⟨by decide, ?_⟩
  unfold unresolved at *
  grind

end Talmud.RumorEndpoint
