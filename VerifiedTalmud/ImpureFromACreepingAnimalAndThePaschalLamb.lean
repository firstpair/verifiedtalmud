import VerifiedTalmud.Catalog
/-! 90b:8–10. The flags mark impurity, purity by the evening, and Rav’s view. On Rav’s view even one who will be pure by evening is unfit by Torah law. The impure men whose seventh day fell on the fourteenth could not offer on that day but could on the next, and the Torah still deferred them. The definition compares the day with the seventh day of their purification. Rabbi Yitzhak is the Amora. -/
namespace Talmud.ImpureFromACreepingAnimalAndThePaschalLamb
open Catalog

def paragraph8 : List String := ["אלא", "לרב", "מדאורייתא", "נמי", "לא", "חזי", "דכתיב", "(במדבר", "ט,", "י)", "איש", "איש", "כי", "יהיה", "טמא", "לנפש", "מי", "לא", "עסקינן", "שחל", "שביעי", "שלו", "להיות", "בערב", "הפסח", "דהיינו", "טומאת", "שרץ", "ואמר", "רחמנא", "נידחי"]
def paragraph9 : List String := ["וכי", "תימא", "ממאי", "דהכי"]
def paragraph10 : List String := ["סבר", "לה", "כרבי", "יצחק", "דאמר", "טמאי", "מת", "מצוה", "היו", "שחל", "שביעי", "שלהן", "להיות", "בערב", "הפסח", "שנאמר", "(במדבר", "ט,", "ו)", "ולא", "יכלו", "לעשות", "הפסח", "ביום", "ההוא", "ביום", "ההוא", "הוא", "דאינן", "יכולין", "לעשות", "אבל", "למחר", "יכולין", "לעשות", "ואמר", "רחמנא", "נדחו"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev slaughterFor (impure pureByEvening ravView : Bool) := !impure || (pureByEvening && !ravView)
abbrev canOffer (day seventh : Nat) : Bool := seventh < day

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["אלא", "לרב", "מדאורייתא"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 37).take 3 = ["כרבי", "יצחק", "דאמר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 0).take 6 = ["אלא", "לרב", "מדאורייתא", "נמי", "לא", "חזי"]) ∧
    (slaughterFor true e true = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 60).take 10 = ["ביום", "ההוא", "הוא", "דאינן", "יכולין", "לעשות", "אבל", "למחר", "יכולין", "לעשות"]) ∧
    (canOffer 14 14 = false ∧ canOffer 15 14 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImpureFromACreepingAnimalAndThePaschalLamb
