import VerifiedTalmud.Catalog
/-! 2a:1, 2a:2, 2a:3. The heading gives thirty-six for the whole. Count the two clauses naming uncles’ wives separately as printed in both aligned texts and take the woman and her daughter as a single item. This is a count of entries only. Count slaughtering outside and offering outside separately. The eleven preceding entries then give thirteen positions. Combining the final pair into one textual unit would reduce that count by one. The last block has six actions and two omissions of positive commandments. Together these itemized lists have 37 entries. Exactly one net reduction gives 36. The arithmetic neither selects a grouping as legally correct nor alters the transmitted list. -/
namespace Talmud.CountingTheOpeningListOfKeritot
open Catalog

def paragraph1 : List String := ["מתני׳", "שלשים", "ושש", "כריתות", "בתורה", "הבא", "על", "האם", "ועל", "אשת", "אב", "ועל", "הכלה", "הבא", "על", "הזכור", "ועל", "הבהמה", "ואשה", "המביאה", "הבהמה", "עליה", "הבא", "על", "אשה", "ובתה", "ואשת", "איש", "הבא", "על", "אחותו", "ועל", "אחות", "אביו", "ועל", "אחות", "אמו", "ועל", "אחות", "אשתו", "ועל", "אשת", "אחיו", "ועל", "אשת", "אחי", "אביו", "ועל", "אשת", "אחי", "אמו", "ועל", "הנדה"]
def paragraph2 : List String := ["והמגדף", "ועובד", "עבודת", "כוכבים", "והנותן", "מזרעו", "למולך", "ובעל", "אוב", "ומחלל", "שבת", "וטמא", "שאכל", "קדש", "והבא", "אל", "המקדש", "טמא", "והאוכל", "חלב", "ודם", "ונותר", "ופיגול", "והשוחט", "ומעלה", "בחוץ"]
def paragraph3 : List String := ["והאוכל", "חמץ", "בפסח", "והאוכל", "והעושה", "מלאכה", "ביום", "הכפורים", "והמפטם", "את", "השמן", "והמפטם", "את", "הקטרת", "והסך", "את", "השמן", "המשחה", "והפסח", "והמילה", "מצות", "עשה"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3

inductive Item where
  | mother | fathersWife | daughterInLaw | male | animalMan | animalWoman | womanDaughter | married | sister | fathersSister | mothersSister | wifesSister | brothersWife | paternalUnclesWife | maternalUnclesWife | menstruant | blasphemy | idolatry | molekh | medium | sabbath | holyFood | temple | fat | blood | leftover | improperIntent | slaughterOutside | offerOutside | leaven | fast | labor | oil | incense | applyOil | pesach | circumcision
  deriving DecidableEq
open Item
def relations : List Item :=
  [mother, fathersWife, daughterInLaw, male, animalMan, animalWoman,
   womanDaughter, married, sister, fathersSister, mothersSister, wifesSister,
   brothersWife, paternalUnclesWife, maternalUnclesWife, menstruant]
def middle : List Item :=
  [blasphemy, idolatry, molekh, medium, sabbath, holyFood, temple, fat,
   blood, leftover, improperIntent, slaughterOutside, offerOutside]
def finalActs : List Item := [leaven, fast, labor, oil, incense, applyOil]
def omissions : List Item := [pesach, circumcision]
def tally (groupings : Nat) :=
  (relations ++ middle ++ finalActs ++ omissions).length - groupings

theorem firstBlock :
    ((words.drop 1).take 4 = ["שלשים", "ושש", "כריתות", "בתורה"] ∧
     (words.drop 43).take 10 = ["ועל", "אשת", "אחי", "אביו", "ועל", "אשת", "אחי", "אמו", "ועל", "הנדה"]) ∧
    (relations.length = 16 ∧ relations[13]? = some paternalUnclesWife ∧ relations[14]? = some maternalUnclesWife) := by
  refine ⟨by decide, ?_⟩
  decide

theorem pairedActions :
    ((words.drop 53).take 4 = ["והמגדף", "ועובד", "עבודת", "כוכבים"] ∧
     (words.drop 76).take 3 = ["והשוחט", "ומעלה", "בחוץ"]) ∧
    (middle.take 11 ++ [slaughterOutside, offerOutside] = middle ∧ middle.length = 13) := by
  refine ⟨by decide, ?_⟩
  decide

theorem heading (n : Nat) :
    ((words.drop 79).take 8 = ["והאוכל", "חמץ", "בפסח", "והאוכל", "והעושה", "מלאכה", "ביום", "הכפורים"] ∧
     (words.drop 97).take 4 = ["והפסח", "והמילה", "מצות", "עשה"]) ∧
    (finalActs.length = 6 ∧ omissions.length = 2 ∧ tally 0 = 37 ∧ (tally n = 36 ↔ n = 1)) := by
  refine ⟨by decide, ?_⟩
  simp [tally, relations, middle, finalActs, omissions] <;> omega

end Talmud.CountingTheOpeningListOfKeritot
