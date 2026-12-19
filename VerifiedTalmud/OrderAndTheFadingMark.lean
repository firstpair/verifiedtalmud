import VerifiedTalmud.Catalog
/-! 62a:1–5. Add the final two substances to the five already named. Assuming a valid seven-part test after the first immersion, disappearance or fading leads to the stain branch. An unchanged mark leads to the dye branch. Require the specified ingredients, including the type of natron, in separate ordered applications of three rubs each. The two example lists have the same sum but only the evenly distributed one can satisfy the stated procedure. -/
namespace Talmud.OrderAndTheFadingMark
open Catalog

def paragraph1 : List String := ["קמוניא", "ואשלג"]
def paragraph2 : List String := ["הטבילו", "ועשה", "על", "גביו", "טהרות", "העביר", "עליו", "שבעה", "סמנין", "ולא", "עבר", "הרי", "זה", "צבע", "הטהרות", "טהורות", "ואינו", "צריך", "להטביל", "עבר", "או", "שדיהה", "הרי", "זה", "כתם", "והטהרות", "טמאות", "וצריך", "להטביל"]
def paragraph3 : List String := ["איזהו", "רוק", "תפל", "כל", "שלא", "טעם", "כלום", "מי", "גריסין", "לעיסת", "גריסין", "של", "פול", "חלוקת", "נפש", "מי", "רגלים", "שהחמיצו"]
def paragraph4 : List String := ["וצריך", "לכסכס", "שלש", "פעמים", "לכל", "אחד", "ואחד", "העבירן", "שלא", "כסדרן", "או", "שהעביר", "שבעה", "סמנין", "כאחת", "לא", "עשה", "ולא", "כלום"]
def paragraph5 : List String := ["גמ׳", "תנא", "נתר", "אלכסנדרית", "ולא", "נתר", "אנטפטרית"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
def context61bp14 : List String := ["מתני׳", "שבעה", "סמנין", "מעבירין", "על", "הכתם", "רוק", "תפל", "ומי", "גריסין", "ומי", "רגלים", "ונתר", "ובורית"]
def repeatImmersion (gone faded : Bool) := gone || faded
def ordered (correct separate ingredients : Bool) (counts : List Nat) :=
  correct && separate && ingredients && (counts == List.replicate 7 3)

theorem textualCase (g f : Bool) :
    ((words.drop 0).take 2 = ["קמוניא", "ואשלג"] ∧
     (words.drop 11).take 5 = ["ולא", "עבר", "הרי", "זה", "צבע"] ∧
     (words.drop 21).take 6 = ["עבר", "או", "שדיהה", "הרי", "זה", "כתם"]) ∧
    (((context61bp14.drop 1).take 5 = ["שבעה", "סמנין", "מעבירין", "על", "הכתם"] ∧ (context61bp14.drop 6).take 8 = ["רוק", "תפל", "ומי", "גריסין", "ומי", "רגלים", "ונתר", "ובורית"]) ∧ (repeatImmersion g f = false ↔ g = false ∧ f = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases g <;> cases f <;> decide

theorem consequence (c s i : Bool) :
    ((words.drop 31).take 3 = ["איזהו", "רוק", "תפל"] ∧
     (words.drop 46).take 3 = ["מי", "רגלים", "שהחמיצו"] ∧
     (words.drop 51).take 5 = ["שלש", "פעמים", "לכל", "אחד", "ואחד"] ∧
     (words.drop 60).take 4 = ["שהעביר", "שבעה", "סמנין", "כאחת"] ∧
     (words.drop 70).take 2 = ["נתר", "אלכסנדרית"]) ∧
    (ordered true true true [2,4,3,3,3,3,3] = false ∧ ordered c s i [3,3,3,3,3,3,3] = true ↔ c = true ∧ s = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> cases i <;> decide

end Talmud.OrderAndTheFadingMark
