import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 137a:7–8. In Rav Huna’s version, acting ahead of the appointed day yields liability on both readings. It is the overdue case, where Friday was the appointed day, that distinguishes Rabbi Yehoshua’s exemption. An exemption uniquely identifies the teacher and the direction of error. Liability is consistent with either direction when Rabbi Eliezer’s ruling is used. The comparison is confined to the two reported errors. -/
namespace Talmud.HunaAndTheTwoSabbathMistakes
open Catalog

def paragraph7 : List String := ["רב", "הונא", "מתני", "חייב", "דתניא", "אמר", "ר\"ש", "בן", "אלעזר", "לא", "נחלקו", "רבי", "אלעזר", "ור'", "יהושע", "על", "מי", "שהיו", "לו", "ב'", "תינוקות", "אחד", "למול", "בשבת", "ואחד", "למול", "אחר", "השבת", "ושכח", "ומל", "את", "של", "אחר", "השבת", "בשבת", "שהוא", "חייב"]
def paragraph8 : List String := ["על", "מה", "נחלקו", "על", "מי", "שהיו", "לו", "ב'", "תינוקות", "א'", "למול", "בע\"ש", "וא'", "למול", "בשבת", "ושכח", "ומל", "את", "של", "ע\"ש", "בשבת", "שר'", "אליעזר", "מחייב", "חטאת", "ורבי", "יהושע", "פוטר"]

def words : List String := paragraph7 ++ paragraph8
def liable (yehoshua early : Bool) := !yehoshua || early

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 0).take 2 = ["רב", "הונא"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 14).take 1 = ["יהושע"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 59).take 1 = ["אליעזר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((paragraph7.drop 5).take 4 = ["אמר", "ר\"ש", "בן", "אלעזר"]) else
  false

theorem textualCase (e : Bool) :
    (participant «rabbi-shimon-b-elazar» = true) ∧
    ((inPassage «rav-huna» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 21).take 7 = ["אחד", "למול", "בשבת", "ואחד", "למול", "אחר", "השבת"] ∧
     (words.drop 34).take 3 = ["בשבת", "שהוא", "חייב"] ∧
     (words.drop 62).take 3 = ["ורבי", "יהושע", "פוטר"]) ∧
    (liable false e ≠ liable true e ↔ e = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (y e : Bool) :
    (participant «rabbi-shimon-b-elazar» = true) ∧
    ((inPassage «rav-huna» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 37).take 3 = ["על", "מה", "נחלקו"] ∧
     (words.drop 58).take 7 = ["שר'", "אליעזר", "מחייב", "חטאת", "ורבי", "יהושע", "פוטר"]) ∧
    ((liable y e = false ↔ y = true ∧ e = false) ∧ liable false e = liable false (!e))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases y <;> cases e <;> decide

end Talmud.HunaAndTheTwoSabbathMistakes
