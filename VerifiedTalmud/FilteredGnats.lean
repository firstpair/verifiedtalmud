import VerifiedTalmud.Catalog
/-! 67a:13–14. The baraita permits drinking from pits, ditches and caves without restraint: moving within its own water is its normal growth, not leaving its place. The flags mark a creature that was filtered out and one that left its place. Gnats are forbidden only when filtered out; unfiltered, they have not left their place and are permitted. -/
namespace Talmud.FilteredGnats
open Catalog

def paragraph13 : List String := ["ומנא", "תימרא", "דתניא", "מנין", "לרבות", "בורות", "שיחין", "ומערות", "ששוחה", "ושותה", "מהן", "ואינו", "נמנע", "ת\"ל", "(ויקרא", "יא,", "ט)", "תאכלו", "מכל", "אשר", "במים", "וליחוש", "דלמא", "פריש", "לדפנא", "והדר", "נפיל", "אלא", "היינו", "רביתיה", "ה\"נ", "היינו", "רביתיה"]
def paragraph14 : List String := ["אמר", "ליה", "רב", "חסדא", "לרב", "הונא", "תניא", "דמסייע", "לך", "כל", "השרץ", "השורץ", "על", "הארץ", "לרבות", "יבחושין", "שסיננן", "טעמא", "דסיננן", "הא", "לא", "סיננן", "שרי"]

def words : List String := paragraph13 ++ paragraph14
abbrev forbiddenCreature (filtered leftItsPlace : Bool) : Bool := filtered || leftItsPlace

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 35).take 2 = ["רב", "חסדא"]) else
  if p = «rav-huna» then decide ((words.drop 37).take 2 = ["לרב", "הונא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 8).take 5 = ["ששוחה", "ושותה", "מהן", "ואינו", "נמנע"]) ∧
    (forbiddenCreature false false = false ∧ forbiddenCreature f true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f l : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 50).take 6 = ["טעמא", "דסיננן", "הא", "לא", "סיננן", "שרי"]) ∧
    (forbiddenCreature true l = true ∧ (forbiddenCreature f l = false ↔ f = false ∧ l = false)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases l <;> decide

end Talmud.FilteredGnats
