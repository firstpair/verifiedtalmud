import VerifiedTalmud.Catalog
/-! 30b:13. Use the ordinary-language categories of the passage. The test classifies by mode of birth and makes no zoological claim about every species of fish. Compare Rabbi Meir’s temporal distinction with the Rabbis’ reading, after Rav Pappa’s question to Abaye about past and future usage. Restrict the temporal comparison to the same classes. -/
namespace Talmud.WhoseWayIsToBeBorn
open Catalog

def words : List String := ["וחכמים", "אומרים", "לא", "נתכוין", "זה", "אלא", "ממי", "שדרכו", "להיוולד", "לאפוקי", "מאי", "לאפוקי", "דגים", "ועופות"]
def context30bp10 : List String := ["חסורי", "מיחסרא", "והכי", "קתני", "הנודר", "מן", "הילודים", "מותר", "בנולדים", "מן", "הנולדים", "אסור", "בילודים", "רבי", "מאיר", "אומר", "אף", "הנודר", "מן", "הנולדים", "מותר", "בילודים", "כי", "היכי", "דנודר", "מן", "הילודים", "מותר", "בנולדים"]
def context30bp11 : List String := ["אמר", "ליה", "רב", "פפא", "לאביי", "למימרא", "דנולדים", "דמתיילדן", "משמע", "אלא", "מעתה", "שני", "בניך", "הנולדים", "לך", "בארץ", "מצרים", "הכי", "נמי", "דאיתיילדן", "הוא"]
def context30bp12 : List String := ["ואלא", "מאי", "דיילידו", "משמע", "אלא", "מעתה", "דכתיב", "הנה", "בן", "נולד", "לבית", "דוד", "יאשיהו", "שמו", "הכי", "נמי", "דהוה", "והא", "עדיין", "מנשה", "לא", "בא", "אלא", "משמע", "הכי", "ומשמע", "הכי", "ובנדרים", "הלך", "אחר", "לשון", "בני", "אדם"]


inductive Class where
  | bornToMother | fish | bird
  deriving DecidableEq
def included : Class → Bool
  | .bornToMother => true
  | _ => false
def futureOnly (k : Class) (already : Bool) := included k && !already

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((context30bp10.drop 13).take 3 = ["רבי", "מאיר", "אומר"]) else
  if p = «rav-pappa» then decide ((context30bp11.drop 2).take 2 = ["רב", "פפא"]) else
  if p = «abaye» then decide ((context30bp11.drop 4).take 1 = ["לאביי"]) else
  false

theorem exceptions (k : Class) :
    ((words.drop 11).take 3 = ["לאפוקי", "דגים", "ועופות"]) ∧
    (included k = false ↔ k = .fish ∨ k = .bird) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem time (k : Class) (b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (context30bp12.drop 27).take 6 = ["ובנדרים", "הלך", "אחר", "לשון", "בני", "אדם"] ∧
     (words.drop 2).take 7 = ["לא", "נתכוין", "זה", "אלא", "ממי", "שדרכו", "להיוולד"]) ∧
    (included k ≠ futureOnly k b ↔ k = .bornToMother ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases b <;> decide

end Talmud.WhoseWayIsToBeBorn
