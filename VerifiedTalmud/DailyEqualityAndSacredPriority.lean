import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 89a:4–6, 89a:8, 89a:9, 89a:10, 89a:11. Model Rabbi Ile’a’s cited wording by assigning a daily quantity to each index below seven. Pairwise equality fixes every quantity from the first and conversely. Compare the blood with the limbs. Encode first as zero and second as one. Atoning blood gives the sin offering priority, while the whole burnt offering takes priority for the limbs. Assign equal rank where this list puts two items together. The rank represents only the precedence displayed here. Use the two explicit comparisons through the firstborn. The two intermediate relations extend the same rank order used for the thanks offering. Refine the block ordering of tithe, birds and meal offerings by the stated priorities within each block. Every bird in this list still precedes either meal offering. -/
namespace Talmud.DailyEqualityAndSacredPriority
open Catalog

def paragraph4 : List String := ["והאי", "מיבעי", "ליה", "לגופיה", "א\"כ", "ניכתוב", "אלה", "תעשו", "ליום"]
def paragraph5 : List String := ["אי", "כתב", "אלה", "תעשו", "ליום", "שבעת", "הימים", "ה\"א", "אלה", "לשבעת", "הימים", "(אין", "מידי", "אחרינא", "לא)", "ליום", "כתיב"]
def paragraph6 : List String := ["ואכתי", "אימא", "אלה", "ליום", "אבל", "שאר", "יומי", "לא", "ידענא", "כמה", "אמר", "קרא", "תעשו", "שיהו", "כל", "העשיות", "שוות"]
def paragraph8 : List String := ["מתני׳", "כל", "המקודש", "מחבירו", "קודם", "את", "חבירו", "דם", "החטאת", "קודם", "לדם", "העולה", "מפני", "שהוא", "מרצה", "איברי", "עולה", "קודמין", "לאימורי", "חטאת", "מפני", "שהוא", "כליל", "לאישים"]
def paragraph9 : List String := ["חטאת", "קודמת", "לאשם", "מפני", "שדמה", "ניתן", "לד'", "קרנות", "על", "היסוד", "אשם", "קודם", "לתודה", "ואיל", "נזיר", "מפני", "שהוא", "קדשי", "קדשים", "תודה", "ואיל", "נזיר", "קודמים", "לשלמים", "מפני", "שהן", "נאכלין", "ליום", "אחד", "וטעונין", "לחם"]
def paragraph10 : List String := ["השלמים", "קודמין", "לבכור", "מפני", "שהן", "טעונין", "מתן", "ד'", "[וסמיכה]", "ונסכים", "ותנופות", "חזה", "ושוק", "הבכור", "קודם", "למעשר", "מפני", "שקדושתו", "מרחם", "ונאכל", "לכהנים"]
def paragraph11 : List String := ["המעשר", "קודם", "לעופות", "מפני", "שהוא", "זבח", "ויש", "בו", "קודש", "קדשים", "דמו", "ואימוריו", "העופות", "קודמין", "למנחות", "מפני", "שהן", "מיני", "דמים", "מנחת", "חוטא", "קודם", "למנחת", "נדבה", "מפני", "שהוא", "בא", "על", "חטא", "חטאת", "העוף", "קודמת", "לעולת", "העוף", "וכן", "בהקדישה:"]
def context89ap3 : List String := ["א\"ר", "אילעא", "דאמר", "קרא", "(במדבר", "כח,", "כד)", "כאלה", "תעשו", "ליום", "שבעת", "ימים", "אלה", "כאלה"]
def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11

inductive Item where
  | sin | guilt | thanks | nazir | peace | firstborn | tithe | birdSin | birdBurnt | mealSin | mealGift
  deriving DecidableEq
def rank : Item → Nat
  | .sin => 0
  | .guilt => 1
  | .thanks | .nazir => 2
  | .peace => 3
  | .firstborn => 4
  | .tithe => 5
  | .birdSin => 6
  | .birdBurnt => 7
  | .mealSin => 8
  | .mealGift => 9
def sinBeforeBurnt (blood : Bool) : Nat := if blood then 0 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ilaa» then decide ((context89ap3.drop 1).take 1 = ["אילעא"]) else
  false

theorem sevenDays (q : Nat → Nat) :
    (inPassage «rabbi-ilaa» = true ∧
     (context89ap3.drop 7).take 5 = ["כאלה", "תעשו", "ליום", "שבעת", "ימים"] ∧
     (words.drop 6).take 3 = ["אלה", "תעשו", "ליום"] ∧
     (words.drop 24).take 2 = ["ליום", "כתיב"] ∧
     (words.drop 39).take 4 = ["שיהו", "כל", "העשיות", "שוות"]) ∧
    ((∀ i j, i < 7 → j < 7 → q i = q j) ↔ ∀ i, i < 7 → q i = q 0) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h i hi
    exact h i 0 hi (by decide)
  · intro h i j hi hj
    exact (h i hi).trans (h j hj).symm

theorem bloodOrLimbs (b : Bool) :
    ((words.drop 50).take 5 = ["דם", "החטאת", "קודם", "לדם", "העולה"] ∧
     (words.drop 58).take 5 = ["איברי", "עולה", "קודמין", "לאימורי", "חטאת"]) ∧
    (sinBeforeBurnt b + sinBeforeBurnt (!b) = 1 ∧ sinBeforeBurnt b ≠ sinBeforeBurnt (!b)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem twoMiddleCases :
    ((words.drop 67).take 3 = ["חטאת", "קודמת", "לאשם"] ∧
     (words.drop 77).take 5 = ["אשם", "קודם", "לתודה", "ואיל", "נזיר"] ∧
     (words.drop 89).take 2 = ["קודמים", "לשלמים"]) ∧
    (rank .sin < rank .guilt ∧ rank .guilt < rank .thanks ∧ rank .thanks = rank .nazir ∧ rank .nazir < rank .peace) := by
  refine ⟨by decide, ?_⟩
  decide

theorem toTheTithe :
    ((words.drop 98).take 3 = ["השלמים", "קודמין", "לבכור"] ∧
     (words.drop 111).take 3 = ["הבכור", "קודם", "למעשר"]) ∧
    (rank .peace < rank .firstborn ∧ rank .firstborn < rank .tithe ∧ rank .peace < rank .tithe) := by
  refine ⟨by decide, ?_⟩
  decide

theorem birdsAndMeal :
    ((words.drop 119).take 3 = ["המעשר", "קודם", "לעופות"] ∧
     (words.drop 131).take 3 = ["העופות", "קודמין", "למנחות"] ∧
     (words.drop 138).take 5 = ["מנחת", "חוטא", "קודם", "למנחת", "נדבה"] ∧
     (words.drop 148).take 5 = ["חטאת", "העוף", "קודמת", "לעולת", "העוף"]) ∧
    (rank .tithe < rank .birdSin ∧ rank .birdSin < rank .birdBurnt ∧ rank .birdBurnt < rank .mealSin ∧ rank .mealSin < rank .mealGift) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DailyEqualityAndSacredPriority
