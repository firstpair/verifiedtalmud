import VerifiedTalmud.Catalog
/-! 88b:9–10. Sins: 0 bloodshed, 1 evil speech, 2 any other. Remedies: 0 none outside sacrifices, 1 the beheaded heifer, 2 the incense. Bloodshed by the beheaded heifer, evil speech by the incense. -/
namespace Talmud.IncenseAtonesForEvilSpeech
open Catalog

def paragraph9 : List String := ["איני", "והא\"ר", "יהושע", "בן", "לוי", "שני", "דברים", "לא", "מצינו", "להן", "כפרה", "בקרבנות", "ומצינו", "לו", "כפרה", "ממקום", "אחר", "ואלו", "הן", "שפיכות", "דמים", "ולשון", "הרע"]
def paragraph10 : List String := ["שפיכות", "דמים", "מעגלה", "ערופה", "ולשון", "הרע", "מקטרת", "דתני", "רב", "חנניה", "מנין", "לקטרת", "שמכפרת", "שנאמר", "(במדבר", "יז,", "יב)", "ויתן", "את", "הקטרת", "ויכפר", "על", "העם"]

def words : List String := paragraph9 ++ paragraph10
abbrev atonedBy (sin : Nat) : Nat := if sin == 0 then 1 else if sin == 1 then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 2).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 5).take 7 = ["שני", "דברים", "לא", "מצינו", "להן", "כפרה", "בקרבנות"]) ∧
    (atonedBy 0 ≠ 0 ∧ atonedBy 1 ≠ 0 ∧ atonedBy 2 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 23).take 7 = ["שפיכות", "דמים", "מעגלה", "ערופה", "ולשון", "הרע", "מקטרת"]) ∧
    (atonedBy 0 = 1 ∧ atonedBy 1 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IncenseAtonesForEvilSpeech
