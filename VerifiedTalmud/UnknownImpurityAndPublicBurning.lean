import VerifiedTalmud.Catalog
/-! 81b:19–22. Concealment represents the qualifying circumstances, unlike water, darkness or rock crevices. Even one person with knowledge defeats the classification. Rabbi Yosei bar Ḥanina explains the public setting as embarrassment. Whole or majority impurity triggers the requirement. Voluntary use of public wood is separate. -/
namespace Talmud.UnknownImpurityAndPublicBurning
open Catalog

def paragraph19 : List String := ["ואי", "זה", "היא", "טומאת", "התהום", "כל", "שלא", "הכיר", "בה", "אחד", "בסוף", "העולם", "אבל", "הכיר", "בה", "אחד", "בסוף", "העולם", "אין", "זה", "טומאת", "התהום"]
def paragraph20 : List String := ["מצאו", "טמון", "בתבן", "בעפר", "ובצרורות", "הרי", "זה", "טומאת", "התהום", "במים", "באפילה", "בנקיקי", "הסלעים", "אין", "זה", "טומאת", "התהום", "ולא", "אמרו", "טומאת", "התהום", "אלא", "למת", "בלבד:"]
def paragraph21 : List String := ["מתני׳", "נטמא", "שלם", "או", "רובו", "שורפין", "אותו", "לפני", "הבירה", "מעצי", "המערכה", "נטמא", "מיעוטו", "והנותר", "שורפין", "אותו", "בחצרותיהן", "או", "על", "גגותיהן", "מעצי", "עצמן", "הציקנין", "שורפין", "אותו", "לפני", "הבירה", "בשביל", "ליהנות", "מעצי", "המערכה:"]
def paragraph22 : List String := ["גמ׳", "מ\"ט", "א\"ר", "יוסי", "בר", "חנינא", "כדי", "לביישן:"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21 ++ paragraph22
abbrev deep224 (corpse concealed known : Bool) := corpse && concealed && !known
abbrev public224 (bad total : Nat) := total < 2 * bad

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 80).take 3 = ["יוסי", "בר", "חנינא"]) else
  false

theorem textualCase (c h k : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 5).take 7 = ["כל", "שלא", "הכיר", "בה", "אחד", "בסוף", "העולם"] ∧
     (words.drop 22).take 5 = ["מצאו", "טמון", "בתבן", "בעפר", "ובצרורות"] ∧
     (words.drop 39).take 7 = ["ולא", "אמרו", "טומאת", "התהום", "אלא", "למת", "בלבד:"]) ∧
    (deep224 c h k = true ↔ c = true ∧ h = true ∧ k = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases h <;> cases k <;> decide

theorem consequence (b t : Nat) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 47).take 8 = ["נטמא", "שלם", "או", "רובו", "שורפין", "אותו", "לפני", "הבירה"] ∧
     (words.drop 57).take 3 = ["נטמא", "מיעוטו", "והנותר"] ∧
     (words.drop 83).take 2 = ["כדי", "לביישן:"]) ∧
    (0 < t → public224 t t ∧ (2 * b < t → ¬ public224 b t)) := by
  refine ⟨by decide, ?_⟩
  unfold public224
  omega

end Talmud.UnknownImpurityAndPublicBurning
