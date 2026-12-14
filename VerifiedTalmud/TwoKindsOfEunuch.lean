import VerifiedTalmud.Catalog
/-! 79b:3–5. A true flag marks one made a eunuch by human action, who once was fit. Rabbi Akiva explains the tradition Rabbi Yehoshua had heard. Rabbi Eliezer reverses the two cases, because one born so may be cured. -/
namespace Talmud.TwoKindsOfEunuch
open Catalog

def paragraph3 : List String := ["מתני׳", "אמר", "רבי", "יהושע", "שמעתי", "שהסריס", "חולץ", "וחולצין", "לאשתו", "והסריס", "לא", "חולץ", "ולא", "חולצין", "לאשתו", "ואין", "לי", "לפרש"]
def paragraph4 : List String := ["א\"ר", "עקיבא", "אני", "אפרש", "סריס", "אדם", "חולץ", "וחולצין", "לאשתו", "מפני", "שהיתה", "לו", "שעת", "הכושר", "סריס", "חמה", "לא", "חולץ", "ולא", "חולצין", "לאשתו", "מפני", "שלא", "היתה", "לו", "שעת", "הכושר"]
def paragraph5 : List String := ["ר'", "אליעזר", "אומר", "לא", "כי", "אלא", "סריס", "חמה", "חולץ", "וחולצין", "לאשתו", "מפני", "שיש", "לו", "רפואה", "סריס", "אדם", "לא", "חולץ", "ולא", "חולצין", "לאשתו", "מפני", "שאין", "לו", "רפואה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev akivaHalitza (manMade : Bool) := manMade
abbrev eliezerHalitza (manMade : Bool) := !manMade

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 2).take 3 = ["רבי", "יהושע", "שמעתי"]) else
  if p = «rabbi-akiva» then decide ((words.drop 19).take 3 = ["עקיבא", "אני", "אפרש"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 45).take 3 = ["ר'", "אליעזר", "אומר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 22).take 10 = ["סריס", "אדם", "חולץ", "וחולצין", "לאשתו", "מפני", "שהיתה", "לו", "שעת", "הכושר"]) ∧
    (akivaHalitza m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 51).take 9 = ["סריס", "חמה", "חולץ", "וחולצין", "לאשתו", "מפני", "שיש", "לו", "רפואה"]) ∧
    (eliezerHalitza m ≠ akivaHalitza m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TwoKindsOfEunuch
