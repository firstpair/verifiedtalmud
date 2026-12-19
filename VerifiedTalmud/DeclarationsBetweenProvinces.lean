import VerifiedTalmud.Catalog
/-! 4b:7–9. In the first exchange read the contrast for Rabba as an exemption even across provincial boundaries in the land. The extra teaching permits omission from the outset. Hold the mishna’s jurisdictional assumptions fixed. The reversed challenge targets Rava. In the reply the alternative contrast is staying within the same province abroad. Model only these proposed readings of the clause, comparing a knowledge test with a border-crossing test. -/
namespace Talmud.DeclarationsBetweenProvinces
open Catalog

def paragraph7 : List String := ["לא", "תימא", "הא", "באותה", "מדינה", "במדינת", "הים", "לא", "צריך", "אלא", "אימא", "ממדינה", "למדינה", "בארץ", "ישראל", "לא", "צריך"]
def paragraph8 : List String := ["הא", "בהדיא", "קתני", "לה", "המביא", "גט", "בארץ", "ישראל", "אינו", "צריך", "לומר", "בפני", "נכתב", "ובפני", "נחתם", "אי", "מההיא", "הוה", "אמינא", "הני", "מילי", "דיעבד", "אבל", "לכתחילה", "לא", "קא", "משמע", "לן"]
def paragraph9 : List String := ["ואיכא", "דמותיב", "לה", "הכי", "הא", "ממדינה", "למדינה", "בארץ", "ישראל", "לא", "צריך"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
def context4bp6 : List String := ["תנן", "המביא", "גט", "ממדינה", "למדינה", "במדינת", "הים", "צריך", "לומר", "בפני", "נכתב", "ובפני", "נחתם", "הא", "באותה", "מדינה", "במדינת", "הים", "לא", "צריך", "לרבא", "ניחא", "לרבה", "קשיא"]
def context4bp10 : List String := ["לרבה", "ניחא", "לרבא", "קשיא", "לא", "תימא", "ממדינה", "למדינה", "בארץ", "ישראל", "לא", "צריך", "אלא", "אימא", "הא", "באותה", "מדינה", "במדינת", "הים", "לא", "צריך"]
def declaration (knowledge overseas crossing : Bool) :=
  if knowledge then overseas else crossing
def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((context4bp6.drop 22).take 1 = ["לרבה"]) else
  if p = «rava» then decide ((context4bp6.drop 20).take 1 = ["לרבא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 9).take 8 = ["אלא", "אימא", "ממדינה", "למדינה", "בארץ", "ישראל", "לא", "צריך"] ∧
     (words.drop 36).take 6 = ["הני", "מילי", "דיעבד", "אבל", "לכתחילה", "לא"]) ∧
    (declaration true false c = false ∧ declaration true true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (o c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 45).take 4 = ["ואיכא", "דמותיב", "לה", "הכי"] ∧
     (words.drop 49).take 7 = ["הא", "ממדינה", "למדינה", "בארץ", "ישראל", "לא", "צריך"]) ∧
    (((context4bp10.drop 12).take 9 = ["אלא", "אימא", "הא", "באותה", "מדינה", "במדינת", "הים", "לא", "צריך"]) ∧ (declaration true o c ≠ declaration false o c ↔ o ≠ c)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases o <;> cases c <;> decide

end Talmud.DeclarationsBetweenProvinces
