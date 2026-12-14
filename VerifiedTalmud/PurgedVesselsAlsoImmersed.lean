import VerifiedTalmud.Catalog
/-! 75b:6–7. The first flag marks a utensil used with heat, the second its purging or heating, and the third immersion. The baraita adds immersion to every case, which Rava derives from the added purification in the verse. -/
namespace Talmud.PurgedVesselsAlsoImmersed
open Catalog

def paragraph6 : List String := ["מתני׳", "הלוקח", "כלי", "תשמיש", "מן", "העובדי", "כוכבים", "את", "שדרכו", "להטביל", "יטביל", "להגעיל", "יגעיל", "ללבן", "באור", "ילבן", "באור", "השפוד", "והאסכלא", "מלבנן", "באור", "הסכין", "שפה", "והיא", "טהורה:"]
def paragraph7 : List String := ["גמ׳", "תנא", "וכולן", "צריכין", "טבילה", "בארבעים", "סאה", "מנהני", "מילי", "אמר", "רבא", "דאמר", "קרא", "(במדבר", "לא,", "כג)", "כל", "דבר", "אשר", "יבא", "באש", "תעבירו", "באש", "וטהר", "הוסיף", "לך", "הכתוב", "טהרה", "אחרת"]

def words : List String := paragraph6 ++ paragraph7
abbrev ready (usedWithFire treated immersed : Bool) := (!usedWithFire || treated) && immersed

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 34).take 4 = ["אמר", "רבא", "דאמר", "קרא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 9).take 8 = ["להטביל", "יטביל", "להגעיל", "יגעיל", "ללבן", "באור", "ילבן", "באור"]) ∧
    (ready false t true = true ∧ (ready true t true = true ↔ t = true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (f t i : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 27).take 5 = ["וכולן", "צריכין", "טבילה", "בארבעים", "סאה"]) ∧
    (ready f t i = true → i = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases t <;> cases i <;> decide

end Talmud.PurgedVesselsAlsoImmersed
