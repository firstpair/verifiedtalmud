import VerifiedTalmud.Catalog
/-! 110b:12–16. Twenty-four: ten in the Temple, four in Jerusalem, ten in the outlying land. Teruma, teruma of the tithe, ḥalla, the first shearing, the gifts of foreleg, jaw and maw, redemption of the son and of the donkey’s firstborn, the ancestral field, the proscribed field and the robbery of a convert. -/
namespace Talmud.TwentyFourGiftsOfThePriesthood
open Catalog

def paragraph12 : List String := ["ת\"ש", "עשרים", "וארבע", "מתנות", "כהונה", "ניתנו", "לאהרן", "ולבניו", "וכולן", "ניתנו", "בכלל", "ופרט", "וכלל", "וברית", "מלח"]
def paragraph13 : List String := ["כל", "המקיימן", "כאילו", "מקיים", "כלל", "ופרט", "וכלל", "וברית", "מלח", "כל", "העובר", "עליהם", "כאילו", "עובר", "על", "כלל", "ופרט", "וכלל", "וברית", "מלח"]
def paragraph14 : List String := ["ואלו", "הן", "עשר", "במקדש", "וד'", "בירושלים", "ועשר", "בגבולים", "עשר", "במקדש", "חטאת", "בהמה", "וחטאת", "העוף", "ואשם", "ודאי", "ואשם", "תלוי", "וזבחי", "שלמי", "צבור", "ולוג", "שמן", "של", "מצורע", "ומותר", "העומר", "ושתי", "הלחם", "ולחם", "הפנים", "ושירי", "מנחות"]
def paragraph15 : List String := ["וארבע", "בירושלים", "הבכורה", "והביכורים", "והמורם", "מן", "התודה", "ואיל", "נזיר", "ועורות", "קדשים"]
def paragraph16 : List String := ["ועשרה", "בגבולין", "תרומה", "ותרומת", "מעשר", "וחלה", "וראשית", "הגז", "והמתנות", "ופדיון", "הבן", "ופדיון", "פטר", "חמור", "ושדה", "אחוזה", "ושדה", "חרמים", "וגזל", "הגר"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
abbrev places : List Nat := [10, 4, 10]
abbrev borderGifts : List String := ["teruma", "teruma of the tithe", "ḥalla", "first shearing", "foreleg jaw and maw", "redemption of the son", "redemption of the donkey", "ancestral field", "proscribed field", "robbery of a convert"]

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 6).take 1 = ["לאהרן"]) else
  false

theorem textualCase  :
    (inPassage «aaron» = true ∧
     (words.drop 1).take 4 = ["עשרים", "וארבע", "מתנות", "כהונה"]) ∧
    (places.foldl (· + ·) 0 = 24) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «aaron» = true ∧
     (words.drop 79).take 2 = ["ועשרה", "בגבולין"]) ∧
    (borderGifts.length = 10 ∧ places.getLast? = some 10) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwentyFourGiftsOfThePriesthood
