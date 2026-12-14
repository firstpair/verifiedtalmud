import VerifiedTalmud.Catalog
/-! 36b:7–10. The flags record that an acute mourner may eat it and that it may be eaten in every dwelling. Rabbi Shimon compares them to teruma; the Rabbis compare them to second tithe. The flags record the two comparisons. -/
namespace Talmud.FirstFruitsAndTheMourner
open Catalog

def paragraph7 : List String := ["ור'", "יוסי", "הגלילי", "תיפוק", "לי'", "מלחם", "עוני", "מי", "שנאכל", "באוני", "יצא", "זה", "שאין", "נאכל", "אלא", "בשמחה"]
def paragraph8 : List String := ["סבר", "ליה", "כרבי", "שמעון", "דתניא", "ביכורים", "אסורין", "לאונן", "ור'", "שמעון", "מתיר"]
def paragraph9 : List String := ["מאי", "טעמא", "דרבנן", "דכתיב", "(דברים", "יב,", "יז)", "לא", "תוכל", "לאכול", "בשעריך", "ואמר", "מר", "תרומת", "ידך", "אלו", "ביכורים", "דאיתקש", "ביכורים", "למעשר", "מה", "מעשר", "אסור", "לאונן", "אף", "ביכורים", "אסור", "לאונן"]
def paragraph10 : List String := ["ורבי", "שמעון", "תרומה", "קרינהו", "רחמנא", "כתרומה", "מה", "תרומה", "מותרת", "לאונן", "אף", "ביכורים", "מותר", "לאונן"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev fitForMatza (eatenByMourner eatenEverywhere : Bool) := eatenByMourner && eatenEverywhere
abbrev mournerMayEat (likeTeruma likeTithe : Bool) := likeTeruma && !likeTithe

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 1).take 3 = ["יוסי", "הגלילי", "תיפוק"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 55).take 4 = ["ורבי", "שמעון", "תרומה", "קרינהו"]) else
  false

theorem textualCase (m e : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 7).take 9 = ["מי", "שנאכל", "באוני", "יצא", "זה", "שאין", "נאכל", "אלא", "בשמחה"]) ∧
    (fitForMatza m e = true ↔ m = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases e <;> decide

theorem consequence (t s : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 61).take 8 = ["מה", "תרומה", "מותרת", "לאונן", "אף", "ביכורים", "מותר", "לאונן"]) ∧
    (mournerMayEat t s = true ↔ t = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

end Talmud.FirstFruitsAndTheMourner
