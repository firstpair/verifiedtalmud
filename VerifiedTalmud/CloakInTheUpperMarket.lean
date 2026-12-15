import VerifiedTalmud.Catalog
/-! 54b:4–5. He studied in the lower market of Tzippori while his cloak lay in the upper market; Rabbi Yitzḥak ben Elazar tells that a snake was once found in it. The text has the gloss (אליעזר) beside בן פדת; the English reads Rabbi Elazar ben Pedat, followed here. Masters of Scripture, masters of Mishna and masters of Talmud each count once, three in all. -/
namespace Talmud.CloakInTheUpperMarket
open Catalog

def paragraph4 : List String := ["באהבתה", "תשגה", "תמיד", "כגון", "רבי", "(אליעזר)", "בן", "פדת", "אמרו", "עליו", "על", "רבי", "(אליעזר)", "שהיה", "יושב", "ועוסק", "בתורה", "בשוק", "התחתון", "של", "ציפורי", "וסדינו", "מוטל", "בשוק", "העליון", "של", "ציפורי", "(תניא)", "א\"ר", "יצחק", "בן", "אלעזר", "פעם", "אחת", "בא", "אדם", "ליטלו", "ומצא", "בו", "שרף"]
def paragraph5 : List String := ["תנא", "דבי", "רב", "ענן", "מאי", "דכתיב", "(שופטים", "ה,", "י)", "רוכבי", "אתונות", "צחורות", "יושבי", "על", "מדין", "[והולכי", "על", "דרך", "שיחו]", "רוכבי", "אתונות", "אלו", "תלמידי", "חכמים", "שמהלכין", "מעיר", "לעיר", "וממדינה", "למדינה", "ללמוד", "(בו)", "תורה", "צחורות", "שעושין", "אותה", "כצהרים", "יושבי", "על", "מדין", "שדנין", "דין", "אמת", "לאמיתו", "והולכי", "אלו", "בעלי", "מקרא", "על", "דרך", "אלו", "בעלי", "משנה", "שיחו", "אלו", "בעלי", "תלמוד", "שכל", "שיחתן", "דברי", "תורה"]

def words : List String := paragraph4 ++ paragraph5
abbrev forgetsCloak (absorbedInTorah : Bool) (marketsApart : Nat) : Bool := absorbedInTorah && decide (marketsApart ≥ 1)
abbrev groups (a b c : Nat) : Nat := a + b + c
abbrev scholar : Person := «rabbi-elazar-b-pedat»
abbrev reporter : Person := «rabbi-yitzhak-b-elazar»
abbrev school : Person := «rav-anan»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 6).take 2 = ["בן", "פדת"]) else
  if p = «rabbi-yitzhak-b-elazar» then decide ((words.drop 29).take 3 = ["יצחק", "בן", "אלעזר"]) else
  if p = «rav-anan» then decide ((words.drop 42).take 2 = ["רב", "ענן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yitzhak-b-elazar» = true ∧
     inPassage «rav-anan» = true ∧
     (words.drop 21).take 6 = ["וסדינו", "מוטל", "בשוק", "העליון", "של", "ציפורי"]) ∧
    (scholar = «rabbi-elazar-b-pedat» ∧ reporter = «rabbi-yitzhak-b-elazar» ∧ forgetsCloak true 1 = true ∧ forgetsCloak false 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b c : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yitzhak-b-elazar» = true ∧
     inPassage «rav-anan» = true ∧
     (words.drop 84).take 12 = ["אלו", "בעלי", "מקרא", "על", "דרך", "אלו", "בעלי", "משנה", "שיחו", "אלו", "בעלי", "תלמוד"]) ∧
    (a = 1 → b = 1 → c = 1 → school = «rav-anan» → groups a b c = 3) := by
  refine ⟨by decide, ?_⟩
  unfold groups
  omega

end Talmud.CloakInTheUpperMarket
