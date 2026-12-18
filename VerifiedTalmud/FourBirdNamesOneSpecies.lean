import VerifiedTalmud.Catalog
/-! 63b:7. Species identifiers are natural numbers. Rabbi Abbahu identifies raa with ayya at 63b:5. Paragraphs 6 and 7 supply the other two equalities. The placement of the phrase about kinds supplies the remaining comparison with dayya. -/
namespace Talmud.FourBirdNamesOneSpecies
open Catalog

def words : List String := ["ומדראה", "היינו", "איה", "מכלל", "דדיה", "לאו", "היינו", "איה", "מאי", "שנא", "התם", "דכתיב", "למינהו", "אאיה", "ומ\"ש", "הכא", "דלא", "כתיב", "למינהו", "אאיה", "אלא", "אדיה", "אלא", "ש\"מ", "דאה", "וראה", "דיה", "ואיה", "אחת", "היא"]

def context63bp5 : List String := ["ופליגא", "דרבי", "אבהו", "דא\"ר", "אבהו", "ראה", "זו", "איה", "ולמה", "נקרא", "שמה", "ראה", "שרואה", "ביותר", "וכן", "הוא", "אומר", "(איוב", "כח,", "ז)", "נתיב", "לא", "ידעו", "עיט", "ולא", "שזפתו", "עין", "איה", "תנא", "עומדת", "בבבל", "ורואה", "נבלה", "בארץ", "ישראל"]
abbrev same2049 (daa raa ayya dayya : Nat) := daa = raa ∧ raa = ayya ∧ dayya = ayya
def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((context63bp5.drop 1).take 2 = ["דרבי", "אבהו"]) else
  false

theorem textualCase (d r a y : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 22).take 8 = ["אלא", "ש\"מ", "דאה", "וראה", "דיה", "ואיה", "אחת", "היא"]) ∧
    (same2049 d r a y → d = y) := by
  refine ⟨by decide, ?_⟩
  unfold same2049
  omega

theorem consequence (d r a y : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 20).take 10 = ["אלא", "אדיה", "אלא", "ש\"מ", "דאה", "וראה", "דיה", "ואיה", "אחת", "היא"]) ∧
    (d = r → r = a → (same2049 d r a y ↔ y = d)) := by
  refine ⟨by decide, ?_⟩
  unfold same2049
  omega

end Talmud.FourBirdNamesOneSpecies
