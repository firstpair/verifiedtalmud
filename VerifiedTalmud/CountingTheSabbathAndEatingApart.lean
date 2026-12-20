import VerifiedTalmud.Catalog
/-! 23b:5, 23b:6, 23b:7. Fix both counting toward seven and not breaking the sequence as true. The two explanations by parallel wording allow these facts with either position on private mourning. While the deceased lies before the mourner, assume neither alternative house is available. Classify by the height attainable for a partition in handbreadths. Use Rabbi Yoḥanan’s reading of Rabban Gamliel’s addition. Compare limits on eating meat and on marital relations. Vary the extension only in the Sabbath case before burial. -/
namespace Talmud.CountingTheSabbathAndEatingApart
open Catalog

def paragraph5 : List String := ["ולמאן", "דאמר", "יש", "אבילות", "בשבת", "הא", "קתני", "אינה", "מפסקת", "משום", "דקבעי", "למיתנא", "סיפא", "מפסיקין", "תנא", "רישא", "אינה", "מפסקת"]
def paragraph6 : List String := ["לימא", "כתנאי", "מי", "שמתו", "מוטל", "לפניו", "אוכל", "בבית", "אחר", "אין", "לו", "בית", "אחר", "אוכל", "בבית", "חברו", "אין", "לו", "בית", "חברו", "עושה", "לו", "מחיצה", "עשרה", "טפחים", "אין", "לו", "דבר", "לעשות", "מחיצה", "מחזיר", "פניו", "ואוכל"]
def paragraph7 : List String := ["ואינו", "מיסב", "ואוכל", "ואינו", "אוכל", "בשר", "ואינו", "שותה", "יין", "ואין", "מברך", "ואין", "מזמן", "ואין", "מברכין", "עליו", "ואין", "מזמנין", "עליו", "ופטור", "מקריאת", "שמע", "ומן", "התפלה", "ומן", "התפילין", "ומכל", "מצות", "האמורות", "בתורה"]
def context23bp4 : List String := ["ואלא", "הא", "קתני", "עולה", "איידי", "דקבעי", "למיתנא", "סיפא", "אינן", "עולים", "תנא", "רישא", "עולה"]
def context23bp8 : List String := ["ובשבת", "מיסב", "ואוכל", "ואוכל", "בשר", "ושותה", "יין", "ומברך", "ומזמן", "ומברכין", "ומזמנין", "עליו", "וחייב", "בקריאת", "שמע", "ובתפלה", "ובתפילין", "ובכל", "מצות", "האמורות", "בתורה", "רבן", "גמליאל", "אומר", "מתוך", "שנתחייב", "באלו", "נתחייב", "בכולן"]
def context23bp9 : List String := ["ואמר", "ר'", "יוחנן", "תשמיש", "המטה", "איכא", "בינייהו"]
def words : List String := paragraph5 ++ paragraph6 ++ paragraph7

inductive Place where
  | otherHouse | friend | screen | turned
  deriving DecidableEq
def place (ownOther friendAvailable : Bool) (height : Nat) : Place :=
  if ownOther then .otherHouse else if friendAvailable then .friend
  else if 10 ≤ height then .screen else .turned
def limits (sabbath extend : Bool) := (!sabbath, !sabbath || !extend)

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((context23bp8.drop 21).take 2 = ["רבן", "גמליאל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context23bp9.drop 2).take 5 = ["יוחנן", "תשמיש", "המטה", "איכא", "בינייהו"]) else
  false

theorem parallel (a b : Bool) :
    ((context23bp4.drop 4).take 6 = ["איידי", "דקבעי", "למיתנא", "סיפא", "אינן", "עולים"] ∧
     (words.drop 9).take 9 = ["משום", "דקבעי", "למיתנא", "סיפא", "מפסיקין", "תנא", "רישא", "אינה", "מפסקת"]) ∧
    (((true,true,a) : Bool × Bool × Bool) = (true,true,b) ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem screen (h : Nat) :
    ((words.drop 38).take 5 = ["עושה", "לו", "מחיצה", "עשרה", "טפחים"] ∧
     (words.drop 48).take 3 = ["מחזיר", "פניו", "ואוכל"]) ∧
    (place false false h = .turned ↔ h < 10) := by
  refine ⟨by decide, ?_⟩
  simp [place]
  <;> split <;> simp_all <;> omega

theorem twoDomains (s : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context23bp8.drop 0).take 7 = ["ובשבת", "מיסב", "ואוכל", "ואוכל", "בשר", "ושותה", "יין"] ∧
     (words.drop 51).take 9 = ["ואינו", "מיסב", "ואוכל", "ואינו", "אוכל", "בשר", "ואינו", "שותה", "יין"]) ∧
    (limits s false ≠ limits s true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.CountingTheSabbathAndEatingApart
