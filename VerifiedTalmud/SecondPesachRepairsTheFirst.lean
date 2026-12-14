import VerifiedTalmud.Catalog
/-! 93a:11–13. Flags: Rabbi’s view, missing the first and missing the second Pesach. On Rabbi Ḥananya ben Akavya’s view the second repairs the first, so karet needs both to be missed. Rabbi reads the verse as karet for failing at the first Pesach, or at the second; missing the first suffices. The model omits the distinction between intentional and unwitting failure. -/
namespace Talmud.SecondPesachRepairsTheFirst
open Catalog

def paragraph11 : List String := ["ורבי", "חנניא", "בן", "עקביא", "סבר", "שני", "תקנתא", "דראשון", "הוא"]
def paragraph12 : List String := ["ושלשתן", "מקרא", "אחד", "דרשו", "(במדבר", "ט,", "יג)", "והאיש", "אשר", "הוא", "טהור", "ובדרך", "לא", "היה", "רבי", "סבר", "(במדבר", "ט,", "יג)", "וחדל", "לעשות", "הפסח", "ונכרתה", "דלא", "עבד", "בראשון", "אי", "נמי", "(במדבר", "ט,", "יג)", "קרבן", "ה'", "לא", "הקריב", "במועדו", "בשני"]
def paragraph13 : List String := ["וממאי", "(דהא)", "חטאו", "ישא", "כרת", "הוא"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev karet (rabbiView missedFirst missedSecond : Bool) := if rabbiView then missedFirst || missedSecond else missedFirst && missedSecond

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hananyah-b-akabia» then decide ((words.drop 0).take 4 = ["ורבי", "חנניא", "בן", "עקביא"]) else
  if p = «rabi» then decide ((words.drop 23).take 2 = ["רבי", "סבר"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-hananyah-b-akabia» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 5).take 4 = ["שני", "תקנתא", "דראשון", "הוא"]) ∧
    (karet false f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-hananyah-b-akabia» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 28).take 7 = ["וחדל", "לעשות", "הפסח", "ונכרתה", "דלא", "עבד", "בראשון"]) ∧
    (karet true true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SecondPesachRepairsTheFirst
