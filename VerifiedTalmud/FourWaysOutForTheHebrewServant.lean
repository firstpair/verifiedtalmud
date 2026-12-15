import VerifiedTalmud.Catalog
/-! 16b:4–7. The four modes are six years, the Jubilee, the Jubilee for the pierced slave, and the maidservant’s signs of puberty; the variable is the number of modes that apply to one person. The first flag marks a man, the second the piercing (otherwise the signs of puberty). Piercing applies only to a man and signs only to a woman, so each person has three of the four. -/
namespace Talmud.FourWaysOutForTheHebrewServant
open Catalog

def paragraph4 : List String := ["ואם", "איתא", "ניתני", "נמי", "מיתת", "אב", "וכ\"ת", "ה\"נ", "תני", "ושייר", "והא", "ארבעה", "קתני", "וכי", "תימא", "תנא", "דבר", "שיש", "לו", "קצבה", "קתני", "ודבר", "שאין", "לו", "קצבה", "לא", "קתני", "והא", "סימנין", "דאין", "להם", "קצבה", "וקתני"]
def paragraph5 : List String := ["וכי", "תימא", "ה\"נ", "כדרב", "ספרא", "והאיכא", "מיתת", "אדון", "דאין", "להם", "קצבה", "וקתני", "מיתת", "אדון", "נמי", "לא", "קתני"]
def paragraph6 : List String := ["ואלא", "ארבעה", "מאי", "ניהו", "שנים", "ויובל", "ויובל", "של", "רציעה", "ואמה", "העבריה", "בסימנים"]
def paragraph7 : List String := ["ה\"נ", "מסתברא", "דקתני", "סיפא", "אי", "אתה", "יכול", "לומר", "ארבעה", "באחד", "מהם", "לפי", "שאין", "סימנים", "באיש", "ואין", "רציעה", "באשה", "ואם", "איתא", "באשה", "מיהא", "משכחת", "לה", "ארבעה", "שמע", "מינה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev kinds : Nat := 4
abbrev perPerson : Nat := 3
abbrev applies (male piercing : Bool) : Bool := if piercing then male else !male

def inPassage (p : Person) : Bool :=
  if p = «rav-safra» then decide ((words.drop 36).take 2 = ["כדרב", "ספרא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-safra» = true ∧
     (words.drop 54).take 8 = ["שנים", "ויובל", "ויובל", "של", "רציעה", "ואמה", "העבריה", "בסימנים"]) ∧
    (n ≤ perPerson → n < kinds) := by
  refine ⟨by decide, ?_⟩
  unfold perPerson kinds
  omega

theorem consequence (m : Bool) :
    (inPassage «rav-safra» = true ∧
     (words.drop 73).take 7 = ["לפי", "שאין", "סימנים", "באיש", "ואין", "רציעה", "באשה"]) ∧
    (applies true true = true ∧ applies false true = false ∧ applies m false = !m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.FourWaysOutForTheHebrewServant
