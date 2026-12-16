import VerifiedTalmud.Catalog
/-! 13b:2–3. Keep Ameimar’s rule for the gentile transaction. For a fellow the proposed Torah rule is money according to Rabbi Yohanan or pulling according to Resh Lakish. On Resh Lakish’s premise changing the party alone does not change this test. The question asks what else the expression teaches. -/
namespace Talmud.AmeimarsAcquisitionRuleAndTheContrast
open Catalog

def paragraph2 : List String := ["אמרי", "ולאמימר", "דאמר", "משיכה", "בעובד", "כוכבים", "קונה", "הניחא", "אי", "סבר", "לה", "כר'", "יוחנן", "דאמר", "דבר", "תורה", "מעות", "קונות", "משיכה", "לא", "אהני", "לעמיתך", "לעמיתך", "בכסף", "לעובד", "כוכבים", "במשיכה"]
def paragraph3 : List String := ["אלא", "אי", "סבר", "לה", "כר\"ל", "דאמר", "משיכה", "מפורשת", "מן", "התורה", "לעמיתך", "במשיכה", "ולעובד", "כוכבים", "במשיכה", "לעמיתך", "למה", "לי"]

def words : List String := paragraph2 ++ paragraph3
abbrev pulling112 (lakish gentile : Bool) := lakish || gentile

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 1).take 1 = ["ולאמימר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 11).take 2 = ["כר'", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 31).take 1 = ["כר\"ל"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 1).take 6 = ["ולאמימר", "דאמר", "משיכה", "בעובד", "כוכבים", "קונה"] ∧
     (words.drop 22).take 5 = ["לעמיתך", "בכסף", "לעובד", "כוכבים", "במשיכה"]) ∧
    (pulling112 l false ≠ pulling112 l true ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (g : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 31).take 6 = ["כר\"ל", "דאמר", "משיכה", "מפורשת", "מן", "התורה"] ∧
     (words.drop 37).take 8 = ["לעמיתך", "במשיכה", "ולעובד", "כוכבים", "במשיכה", "לעמיתך", "למה", "לי"]) ∧
    (pulling112 true g = true ∧ pulling112 true g = pulling112 true (!g)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.AmeimarsAcquisitionRuleAndTheContrast
