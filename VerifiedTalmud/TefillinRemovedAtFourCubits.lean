import VerifiedTalmud.Catalog
/-! 127b:10–11. Distances in cubits. He removed them four cubits away; any nearer point falls short of that distance. The flags mark holy items and a place of impurity. They supposed he held that holy things may not be brought into an unclean place. -/
namespace Talmud.TefillinRemovedAtFourCubits
open Catalog

def paragraph10 : List String := ["הלך", "רבי", "יהושע", "ותלמידיו", "כיון", "שהגיע", "לפתח", "ביתה", "חלץ", "תפיליו", "ברחוק", "ארבע", "אמות", "ונכנס", "ונעל", "הדלת", "בפניהן", "אחר", "שיצא", "ירד", "וטבל", "ושנה", "לתלמידיו"]
def paragraph11 : List String := ["ואמר", "(להן)", "בשעה", "שחלצתי", "תפילין", "במה", "חשדתוני", "אמרנו", "כסבור", "רבי", "לא", "יכנסו", "דברי", "קדושה", "במקום", "טומאה"]

def words : List String := paragraph10 ++ paragraph11
abbrev removedFarEnough (distanceCubits : Nat) : Prop := 4 ≤ distanceCubits
abbrev mayEnterWithTefillin (holyItems impurePlace : Bool) := !(holyItems && impurePlace)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 0).take 3 = ["הלך", "רבי", "יהושע"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 8).take 5 = ["חלץ", "תפיליו", "ברחוק", "ארבע", "אמות"]) ∧
    (removedFarEnough 4 ∧ (d < 4 → ¬ removedFarEnough d)) := by
  refine ⟨by decide, ?_⟩
  unfold removedFarEnough
  omega

theorem consequence (p : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 33).take 6 = ["לא", "יכנסו", "דברי", "קדושה", "במקום", "טומאה"]) ∧
    (mayEnterWithTefillin true true = false ∧ mayEnterWithTefillin false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TefillinRemovedAtFourCubits
