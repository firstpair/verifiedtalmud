import VerifiedTalmud.Catalog
/-! 42a:10–12. The flags mark that a gentile bent it and that Rava’s view is taken. In Abaye’s answer bending nullifies only when a gentile bent the idol; a Jew’s bending does not. Rava: by law a Jew’s bending also nullifies, but the Sages decreed against it, lest he lift the idol first and it become an idol in a Jew’s possession, which is never nullified. In practice only a gentile’s bending counts. -/
namespace Talmud.JewBentTheIdol
open Catalog

def paragraph10 : List String := ["אמר", "אביי", "שפחסה", "וכי", "פחסה", "מאי", "הוי", "והא", "תנן", "פחסה", "אע\"פ", "שלא", "חסרה", "בטלה"]
def paragraph11 : List String := ["הני", "מילי", "דפחסה", "עובד", "כוכבים", "אבל", "פחסה", "ישראל", "לא", "בטלה"]
def paragraph12 : List String := ["ורבא", "אמר", "לעולם", "כי", "פחסה", "ישראל", "נמי", "בטלה", "אלא", "גזרה", "דלמא", "מגבה", "לה", "והדר", "מבטיל", "לה", "והוי", "עבודת", "כוכבים", "ביד", "ישראל", "וכל", "עבודת", "כוכבים", "ביד", "ישראל", "אינה", "בטלה", "לעולם"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev nullifiedInLaw (byGentile ravaView : Bool) : Bool := byGentile || ravaView
abbrev nullifiedInPractice (byGentile : Bool) : Bool := byGentile

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 24).take 1 = ["ורבא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 19).take 5 = ["אבל", "פחסה", "ישראל", "לא", "בטלה"]) ∧
    (nullifiedInLaw false false = false ∧ nullifiedInLaw true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (g : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 26).take 6 = ["לעולם", "כי", "פחסה", "ישראל", "נמי", "בטלה"]) ∧
    (nullifiedInLaw g true = true ∧ nullifiedInPractice false = false ∧ nullifiedInPractice true = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.JewBentTheIdol
