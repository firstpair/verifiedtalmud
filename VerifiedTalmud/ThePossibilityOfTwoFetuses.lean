import VerifiedTalmud.Catalog
/-! 77b:11. Assume the two-source possibility of the cited baraita. Rabbi Elazar and Rabbi Yoḥanan’s reported criteria differ when a fetus is present but unattached. The baraita imposes the stringencies associated with two. In the hypothesized two-pair account one missing member belongs to each original pair. For exactly a placenta from one and a fetus from the other, both complementary losses must be allowed. The possibility is enough for this argument. -/
namespace Talmud.ThePossibilityOfTwoFetuses
open Catalog

def words : List String := ["שאני", "אומר", "שמא", "נימוח", "שפיר", "של", "שליא", "שמא", "נימוחה", "שליתו", "של", "שפיר:"]
def context77bp8 : List String := ["אלא", "אי", "אתמר", "הכי", "אתמר", "א\"ר", "אלעזר", "לא", "שנו", "אלא", "שאינה", "קשורה", "בולד", "אבל", "קשורה", "בולד", "אין", "חוששין", "לולד", "אחר"]
def context77bp9 : List String := ["ור'", "יוחנן", "אמר", "אנו", "אין", "לנו", "אלא", "שליא", "בלא", "ולד", "אבל", "יש", "עמה", "ולד", "בין", "קשורה", "בולד", "בין", "אין", "קשורה", "בולד", "אין", "חוששין", "לולד", "אחר", "והיינו", "דאמר", "ר'", "ירמיה", "לחומרא", "אמרה", "ר'", "אלעזר"]
def context77bp10 : List String := ["תניא", "כוותיה", "דר'", "אלעזר", "המפלת", "מין", "בהמה", "חיה", "ועוף", "ושליא", "עמהן", "בזמן", "שקשורה", "בהן", "אין", "חוששין", "לולד", "אחר", "אינה", "קשורה", "בהן", "הריני", "מטיל", "עליה", "חומר", "שני", "ולדות"]


def concern (found attached strict : Bool) := !found || (strict && !attached)
def twoSources (missingFetus missingPlacenta : Bool) := missingFetus && missingPlacenta

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((context77bp8.drop 6).take 1 = ["אלעזר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context77bp9.drop 1).take 1 = ["יוחנן"]) else
  false

theorem disagreement (found tied : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context77bp10.drop 18).take 9 = ["אינה", "קשורה", "בהן", "הריני", "מטיל", "עליה", "חומר", "שני", "ולדות"] ∧
     (words.drop 2).take 5 = ["שמא", "נימוח", "שפיר", "של", "שליא"]) ∧
    (concern found tied true ≠ concern found tied false ↔ found = true ∧ tied = false) := by
  refine ⟨by decide, ?_⟩
  cases found <;> cases tied <;> decide

theorem pairing (f p : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (context77bp10.drop 18).take 9 = ["אינה", "קשורה", "בהן", "הריני", "מטיל", "עליה", "חומר", "שני", "ולדות"] ∧
     (words.drop 7).take 5 = ["שמא", "נימוחה", "שליתו", "של", "שפיר:"]) ∧
    ((twoSources f p ≠ twoSources f false ↔ f = true ∧ p = true) ∧ twoSources f p = twoSources p f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases p <;> decide

end Talmud.ThePossibilityOfTwoFetuses
