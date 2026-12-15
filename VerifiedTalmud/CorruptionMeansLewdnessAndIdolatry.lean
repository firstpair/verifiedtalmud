import VerifiedTalmud.Catalog
/-! 28b:16–17. The first flag says the matter is lewdness, the second that it is idolatry; either is what the word means there. The first flag says a blemish disqualifies this kind of animal, the second that it was used for lewdness or idolatry; exactly then it is disqualified. -/
namespace Talmud.CorruptionMeansLewdnessAndIdolatry
open Catalog

def paragraph16 : List String := ["מאי", "תלמודא", "חסורי", "מיחסרא", "והכי", "קתני", "מנין", "שהן", "אסורין", "ת\"ל", "(ויקרא", "כב,", "כה)", "כי", "משחתם", "בהם", "מום", "בם", "ותנא", "דבי", "ר'", "ישמעאל", "כל", "מקום", "שנאמר", "השחתה", "אינו", "אלא", "דבר", "ערוה", "ועבודת", "כוכבים"]
def paragraph17 : List String := ["דבר", "ערוה", "דכתיב", "(בראשית", "ו,", "יב)", "כי", "השחית", "כל", "בשר", "וגו'", "עבודת", "כוכבים", "דכתיב", "(דברים", "ד,", "טז)", "פן", "תשחיתון", "ועשיתם", "לכם", "פסל", "תמונת", "כל", "סמל", "כל", "שהמום", "פוסל", "בהן", "דבר", "ערוה", "ועבודת", "כוכבים", "פוסלין", "בהן"]

def words : List String := paragraph16 ++ paragraph17
abbrev schoolReading (p : Person) (lewdness idolatry : Bool) : Bool := decide (p = «rabbi-yishmael-b-elisha») && (lewdness || idolatry)
abbrev disqualified (blemishDisqualifies lewdOrIdol : Bool) : Bool := blemishDisqualifies && lewdOrIdol

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 21).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 22).take 10 = ["כל", "מקום", "שנאמר", "השחתה", "אינו", "אלא", "דבר", "ערוה", "ועבודת", "כוכבים"]) ∧
    (schoolReading «rabbi-yishmael-b-elisha» a b = true ↔ (a = true ∨ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 57).take 10 = ["כל", "שהמום", "פוסל", "בהן", "דבר", "ערוה", "ועבודת", "כוכבים", "פוסלין", "בהן"]) ∧
    (disqualified a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.CorruptionMeansLewdnessAndIdolatry
