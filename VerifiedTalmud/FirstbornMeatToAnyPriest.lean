import VerifiedTalmud.Catalog
/-! 102b:22–27. The first flag marks one who immersed that day, the second the reading that the firstborn’s meat is for any priest. Rav Aḥai asks why he did not claim the firstborn. The first flag marks a bathhouse, the second thinking that is compelled. Rabba bar bar Ḥana in Rabbi Yoḥanan’s name forbids it there, but compulsion differs. -/
namespace Talmud.FirstbornMeatToAnyPriest
open Catalog

def paragraph22 : List String := ["פריך", "רב", "אחאי", "לימא", "ליה", "תן", "לי", "מבכור", "ואוכל"]
def paragraph23 : List String := ["משום", "דא\"ל", "ומה", "במקום", "שהורע", "כחי", "בחטאת", "אצל", "נשיי", "ועבדיי", "דחיתיך", "מחטאת", "ישראל", "מקום", "שיפה", "כחי", "בבכור", "דכוליה", "דילי", "היא", "אינו", "דין", "שאדחך", "ממנו"]
def paragraph24 : List String := ["ומה", "אם", "דחיתני", "מחטאת", "שכשם", "שהורע", "כחך", "כך", "הורע", "כחי", "תדיחני", "מבכור", "שכשם", "שיפה", "כחך", "כך", "יפה", "כחי"]
def paragraph25 : List String := ["הרי", "הוא", "אומר", "(במדבר", "יח,", "יז)", "את", "דמם", "תזרוק", "על", "המזבח", "ואת", "חלבם", "תקטיר", "ובשרם", "יהיה", "לך", "בא", "זרוק", "ואכול"]
def paragraph26 : List String := ["ואידך", "פריך", "מי", "כתיב", "ובשרם", "לכהן", "הזורק", "ובשרם", "יהיה", "לך", "כתיב", "אפי'", "לכהן", "אחר"]
def paragraph27 : List String := ["והיכי", "עביד", "הכי", "והאמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "בכל", "מקום", "מותר", "להרהר", "חוץ", "ממרחץ", "ומבית", "הכסא", "לאונסו", "שאני:"]

def words : List String := paragraph22 ++ paragraph23 ++ paragraph24 ++ paragraph25 ++ paragraph26 ++ paragraph27
abbrev mayEatFirstborn (tevulYom anyPriestVerse : Bool) : Bool := anyPriestVerse
abbrev mayThink (bathhouse compelled : Bool) : Bool := !bathhouse || compelled

def inPassage (p : Person) : Bool :=
  if p = «rav-achai» then decide ((words.drop 0).take 3 = ["פריך", "רב", "אחאי"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 89).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 93).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-achai» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 9 = ["פריך", "רב", "אחאי", "לימא", "ליה", "תן", "לי", "מבכור", "ואוכל"]) ∧
    (mayEatFirstborn t true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-achai» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 95).take 10 = ["בכל", "מקום", "מותר", "להרהר", "חוץ", "ממרחץ", "ומבית", "הכסא", "לאונסו", "שאני:"]) ∧
    (mayThink true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.FirstbornMeatToAnyPriest
