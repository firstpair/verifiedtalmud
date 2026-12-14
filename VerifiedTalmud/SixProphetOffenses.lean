import VerifiedTalmud.Catalog
/-! 89a:12–13. Count the two groups of three as disjoint. A true flag means the Torah specifies the method. The rule is applied here to the three offenses judged by a court. -/
namespace Talmud.SixProphetOffenses
open Catalog

def paragraph12 : List String := ["גמ׳", "תנו", "רבנן", "שלשה", "מיתתן", "בידי", "אדם", "ושלשה", "מיתתן", "בידי", "שמים", "המתנבא", "מה", "שלא", "שמע", "ומה", "שלא", "נאמר", "לו", "והמתנבא", "בשם", "עבודת", "כוכבים", "מיתתן", "בידי", "אדם", "הכובש", "את", "נבואתו", "והמוותר", "על", "דברי", "נביא", "ונביא", "שעבר", "על", "דברי", "עצמו", "מיתתן", "בידי", "שמים"]
def paragraph13 : List String := ["מנהני", "מילי", "אמר", "רב", "יהודה", "אמר", "רב", "דאמר", "קרא", "(דברים", "יח,", "כ)", "אך", "הנביא", "אשר", "יזיד", "לדבר", "דבר", "בשמי", "זה", "המתנבא", "מה", "שלא", "שמע", "ואשר", "לא", "צויתיו", "הא", "לחבירו", "צויתיו", "זה", "המתנבא", "מה", "שלא", "נאמר", "לו", "ואשר", "ידבר", "בשם", "אלהים", "אחרים", "זה", "המתנבא", "בשם", "עבודת", "כוכבים", "וכתיב", "ומת", "הנביא", "ההוא", "וכל", "מיתה", "האמורה", "בתורה", "סתם", "אינה", "אלא", "חנק"]

def words : List String := paragraph12 ++ paragraph13
abbrev strangled (methodStated : Bool) := !methodStated

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 45).take 1 = ["יהודה"]) else
  if p = «rav» then decide ((words.drop 46).take 3 = ["אמר", "רב", "דאמר"]) else
  false

theorem textualCase (h s : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 3).take 8 = ["שלשה", "מיתתן", "בידי", "אדם", "ושלשה", "מיתתן", "בידי", "שמים"]) ∧
    (h = 3 → s = 3 → h + s = 6 ∧ h = s) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (m : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 91).take 8 = ["וכל", "מיתה", "האמורה", "בתורה", "סתם", "אינה", "אלא", "חנק"]) ∧
    (strangled m = true ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.SixProphetOffenses
