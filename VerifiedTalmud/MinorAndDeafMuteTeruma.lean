import VerifiedTalmud.Catalog
/-! 113a:2–3. The minor married to a priest eats; the deaf-mute woman does not. A decree, lest a deaf-mute priest feed teruma to his deaf-mute wife. -/
namespace Talmud.MinorAndDeafMuteTeruma
open Catalog

def paragraph2 : List String := ["ומאי", "שנא", "קטנה", "דאכלה", "בתרומה", "ומאי", "שנא", "חרשת", "דלא", "אכלה", "בתרומה", "דתנן", "העיד", "רבי", "יוחנן", "בן", "גודגדא", "על", "החרשת", "שהשיאה", "אביה", "שיוצאה", "בגט", "ועל", "קטנה", "בת", "ישראל", "שנשאת", "לכהן", "שאוכלת", "בתרומה", "ואילו", "חרשת", "לא", "אכלה"]
def paragraph3 : List String := ["גזירה", "שמא", "יאכיל", "חרש", "בחרשת", "וליכול", "קטן", "אוכל", "נבלות", "הוא"]

def words : List String := paragraph2 ++ paragraph3
abbrev eatsTeruma (marriedToPriest deafMute : Bool) := marriedToPriest && !deafMute
abbrev decreed (wifeDeafMute deafMuteHusbandFeared : Bool) := wifeDeafMute && deafMuteHusbandFeared

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-gudgada» then decide ((words.drop 14).take 3 = ["יוחנן", "בן", "גודגדא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yohanan-b-gudgada» = true ∧
     (words.drop 23).take 8 = ["ועל", "קטנה", "בת", "ישראל", "שנשאת", "לכהן", "שאוכלת", "בתרומה"]) ∧
    (eatsTeruma true d = !d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yohanan-b-gudgada» = true ∧
     (words.drop 35).take 5 = ["גזירה", "שמא", "יאכיל", "חרש", "בחרשת"]) ∧
    (decreed w true = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.MinorAndDeafMuteTeruma
