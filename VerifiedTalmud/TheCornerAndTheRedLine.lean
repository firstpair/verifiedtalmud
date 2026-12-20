import VerifiedTalmud.Catalog
import VerifiedTalmud.AscentAtTheSouthwestCorner
/-! 63b:1, 63b:2–3, 63b:10, 63b:11. Use the ordinary and exceptional routes of the preceding mishna. Compare the westward ascent predicate with westward descent for every route. In the proposal, the sin offering supplies the northern condition to the meal offering and the meal offering supplies the southwest location to the bird sin offering. Keep these two transferred features distinct. Follow Rav Ashi’s distinction of pinching and sprinkling. For the latter require life blood below the line and compare with the location-free reading. The clarification changes the act in the location-free clause to squeezing. Under the stated condition even omission of squeezing leaves a valid sprinkling. -/
namespace Talmud.TheCornerAndTheRedLine
open Catalog

def paragraph1 : List String := ["ומקיפין", "ויורדין", "דרך", "שמאל", "חוץ", "מן", "העולה", "לג'", "אלו", "שהיו", "עולין", "ויורדין", "על", "העקב:"]
def paragraph2 : List String := ["גמ׳", "מנא", "ה\"מ", "א\"ר", "יהושע", "אמר", "קרא", "(ויקרא", "ה,", "יא)", "לא", "ישים", "עליה", "שמן", "ולא", "יתן", "עליה", "לבונה", "כי", "חטאת", "היא", "חטאת", "קרויה", "מנחה", "ומנחה", "קרויה", "חטאת"]
def paragraph3 : List String := ["מה", "חטאת", "טעונה", "צפון", "אף", "מנחה", "טעונה", "צפון", "ומה", "מנחה", "בקרן", "מערבית", "דרומית", "אף", "חטאת", "בקרן", "מערבית", "דרומית"]
def paragraph10 : List String := ["תנינא", "להא", "דת\"ר", "מלקה", "בכל", "מקום", "במזבח", "כשירה", "היזה", "דמה", "בכל", "מקום", "כשירה", "היזה", "ולא", "מיצה", "כשירה", "ובלבד", "שיתן", "מחוט", "הסיקרא", "ולמטה", "מדם", "הנפש"]
def paragraph11 : List String := ["מאי", "קאמר", "ה\"ק", "מלקה", "בכל", "מקום", "במזבח", "כשירה", "מיצה", "דמה", "בכ\"מ", "במזבח", "כשירה"]
def context63bp9 : List String := ["בכל", "מקום", "היתה", "כשירה", "[וכו']:", "מאי", "קאמר", "אמר", "רב", "אשי", "ה\"ק", "בכל", "מקום", "היתה", "כשירה", "למליקתה", "אלא", "זה", "היה", "מקומה", "להזאתה"]
def context63ap20 : List String := ["כל", "העולין", "למזבח", "עולין", "דרך", "ימין"]
def context64ap1 : List String := ["שאם", "היזה", "ולא", "מיצה", "כשירה", "ובלבד", "שיתן", "מחוט", "הסיקרא", "ולמטה", "מדם", "הנפש:"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph10 ++ paragraph11

open AscentAtTheSouthwestCorner
def valid (lifeBlood below : Bool) := lifeBlood && below

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 18).take 1 = ["יהושע"]) else
  if p = «rav-ashi» then decide ((context63bp9.drop 8).take 2 = ["רב", "אשי"]) else
  false

theorem reverseTheRoute (r : Route) :
    ((context63ap20.drop 3).take 3 = ["עולין", "דרך", "ימין"] ∧
     (words.drop 0).take 4 = ["ומקיפין", "ויורדין", "דרך", "שמאל"] ∧
     (words.drop 10).take 4 = ["עולין", "ויורדין", "על", "העקב:"]) ∧
    (((!eastUp r) = westDown r) ↔ r ≠ .ordinary) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem twoWayComparison (n sw : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 35).take 6 = ["חטאת", "קרויה", "מנחה", "ומנחה", "קרויה", "חטאת"] ∧
     (words.drop 41).take 4 = ["מה", "חטאת", "טעונה", "צפון"] ∧
     (words.drop 54).take 5 = ["אף", "חטאת", "בקרן", "מערבית", "דרומית"]) ∧
    ((n && sw) ≠ (n || sw) ↔ n ≠ sw) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases sw <;> decide

theorem qualifiedSprinkling (b low : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 72).take 4 = ["היזה", "ולא", "מיצה", "כשירה"] ∧
     (words.drop 76).take 7 = ["ובלבד", "שיתן", "מחוט", "הסיקרא", "ולמטה", "מדם", "הנפש"]) ∧
    (valid b low ≠ b ↔ b = true ∧ low = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases low <;> decide

theorem squeezing (b low squeezed : Bool) :
    (inPassage «rav-ashi» = true ∧
     (context64ap1.drop 0).take 5 = ["שאם", "היזה", "ולא", "מיצה", "כשירה"] ∧
     (context64ap1.drop 5).take 7 = ["ובלבד", "שיתן", "מחוט", "הסיקרא", "ולמטה", "מדם", "הנפש:"] ∧
     (words.drop 91).take 5 = ["מיצה", "דמה", "בכ\"מ", "במזבח", "כשירה"]) ∧
    (valid b low ≠ (valid b low && squeezed) ↔ b = true ∧ low = true ∧ squeezed = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases low <;> cases squeezed <;> decide

end Talmud.TheCornerAndTheRedLine
