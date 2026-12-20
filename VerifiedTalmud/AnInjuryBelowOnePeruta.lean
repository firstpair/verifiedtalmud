import VerifiedTalmud.Catalog
/-! 32b:4. Rabbi Ami reports Rabbi Yoḥanan. Hold the other requirements fixed. A case of lashes in this comparison establishes warning and a value below one peruta, using whole perutot of compensable damage. Keep warning present. At the first whole peruta the result changes from lashes to compensation. This supplies the objection before the specific scriptural reply. -/
namespace Talmud.AnInjuryBelowOnePeruta
open Catalog

def words : List String := ["והרי", "חובל", "בחבירו", "דאיכא", "ממון", "ומלקות", "ממונא", "משלם", "מילקא", "לא", "לקי", "וכי", "תימא", "הני", "מילי", "היכא", "דלא", "אתרו", "ביה", "אבל", "אתרו", "ביה", "מילקא", "לקי", "ממונא", "לא", "משלם", "והאמר", "ר'", "אמי", "א\"ר", "יוחנן", "הכהו", "הכאה", "שאין", "בה", "שוה", "פרוטה", "לוקה", "היכי", "דמי", "אי", "דלא", "אתרו", "ביה", "אמאי", "לוקה", "אלא", "פשיטא", "דאתרו", "ביה", "וטעמא", "דלית", "בה", "שוה", "פרוטה", "הא", "אית", "בה", "שוה", "פרוטה", "ממונא", "משלם", "מילקא", "לא", "לקי"]


def compensation (value : Nat) := 1 ≤ value
def flog (warned : Bool) (value : Nat) := warned = true ∧ value < 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 29).take 2 = ["אמי", "א\"ר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 31).take 1 = ["יוחנן"]) else
  false

theorem warning (w : Bool) (v : Nat) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 32).take 7 = ["הכהו", "הכאה", "שאין", "בה", "שוה", "פרוטה", "לוקה"] ∧
     (words.drop 41).take 6 = ["אי", "דלא", "אתרו", "ביה", "אמאי", "לוקה"]) ∧
    (flog w v ↔ w = true ∧ v = 0) := by
  refine ⟨by decide, ?_⟩
  cases w <;> simp [flog] <;> omega

theorem paymentPriority (v : Nat) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 48).take 3 = ["פשיטא", "דאתרו", "ביה"] ∧
     (words.drop 56).take 10 = ["הא", "אית", "בה", "שוה", "פרוטה", "ממונא", "משלם", "מילקא", "לא", "לקי"]) ∧
    ((compensation v ↔ ¬ flog true v) ∧ ((flog true v ∧ compensation (v+1)) ↔ v = 0)) := by
  refine ⟨by decide, ?_⟩
  simp [compensation, flog] <;> omega

end Talmud.AnInjuryBelowOnePeruta
