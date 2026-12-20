import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 135a:15–16, 135a:17. Take the maintenance case reported by Rabbi Mani bar Pattish in the name of Rabbi Yannai. Excluding the wool alone leaves the loss from shearing within the consecration. Both reservations are needed to meet this objection. Use the following comparison between Rabbi Yosei and Rabbi Meir for a dedication embracing a vital part. In this case the sanctity extends throughout. The two settings therefore differ just when both exclusions were made. -/
namespace Talmud.TheReservationOfFleeceAndLoss
open Catalog

def paragraph15 : List String := ["אי", "הכי", "קדשי", "מזבח", "נמי", "כחשי"]
def paragraph16 : List String := ["קדשי", "בדק", "הבית", "נמי", "כחשי", "דאמר", "חוץ", "מגיזה", "וכחישה"]
def paragraph17 : List String := ["קדשי", "מזבח", "נמי", "דאמר", "חוץ", "מגיזה", "וכחישה", "אפ\"ה", "פשטה", "קדושה", "בכולה"]
def context135ap14 : List String := ["אמר", "ר'", "מני", "בר", "פטיש", "משום", "ר'", "ינאי", "הכא", "במקדיש", "בהמתו", "לבדק", "הבית", "חוץ", "מגיזותיה", "סד\"א", "ליגזוז", "וליתיב", "ליה", "אמר", "קרא", "צאנך", "ולא", "צאן", "של", "הקדש"]
def context135ap18 : List String := ["ומנא", "תימרא", "דאמר", "ר'", "יוסי", "והלא", "במוקדשין", "האומר", "רגלה", "של", "זו", "עולה", "כולה", "עולה", "ואפי'", "לר\"מ", "דאמר", "אין", "כולה", "עולה", "הני", "מילי", "דאקדיש", "דבר", "שאין", "הנשמה", "תלויה", "בו", "אבל", "הקדיש", "דבר", "שהנשמה", "תלויה", "בו", "קדשה"]
def words : List String := paragraph15 ++ paragraph16 ++ paragraph17

def reserved (altar fleece weakening : Bool) := !altar && fleece && weakening

def inPassage (p : Person) : Bool :=
  if p = «rav-mani-b-patish» then decide ((context135ap14.drop 2).take 3 = ["מני", "בר", "פטיש"]) else
  if p = «rabbi-yannai» then decide ((context135ap14.drop 5).take 3 = ["משום", "ר'", "ינאי"]) else
  if p = «rabbi-meir» then decide ((context135ap18.drop 15).take 1 = ["לר\"מ"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context135ap18.drop 2).take 3 = ["דאמר", "ר'", "יוסי"]) else
  false

theorem twoReservations (f w : Bool) :
    (inPassage «rav-mani-b-patish» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 2).take 4 = ["קדשי", "מזבח", "נמי", "כחשי"] ∧
     (words.drop 6).take 9 = ["קדשי", "בדק", "הבית", "נמי", "כחשי", "דאמר", "חוץ", "מגיזה", "וכחישה"]) ∧
    (reserved false f w = true ↔ f = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases w <;> decide

theorem spread (f w : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 15).take 11 = ["קדשי", "מזבח", "נמי", "דאמר", "חוץ", "מגיזה", "וכחישה", "אפ\"ה", "פשטה", "קדושה", "בכולה"]) ∧
    (reserved true f w = false ∧ (reserved false f w ≠ reserved true f w ↔ f = true ∧ w = true)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases w <;> decide

end Talmud.TheReservationOfFleeceAndLoss
