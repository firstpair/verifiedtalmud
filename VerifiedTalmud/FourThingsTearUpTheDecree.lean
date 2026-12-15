import VerifiedTalmud.Catalog
/-! 16b:6–7. Rabbi Yitzḥak lists four, charity, crying out, a change of name and a change of deeds; some add a change of place, making five. Abram, told to leave his land and then promised to become a great nation; anyone the model marks as so moving is Abraham. The other view credits the merit of the Land of Israel. -/
namespace Talmud.FourThingsTearUpTheDecree
open Catalog

def paragraph6 : List String := ["וא\"ר", "יצחק", "ד'", "דברים", "מקרעין", "גזר", "דינו", "של", "אדם", "אלו", "הן", "צדקה", "צעקה", "שינוי", "השם", "ושינוי", "מעשה", "צדקה", "דכתיב", "(משלי", "י,", "ב)", "וצדקה", "תציל", "ממות", "צעקה", "דכתיב", "(תהלים", "קז,", "כח)", "ויצעקו", "אל", "ה'", "בצר", "להם", "וממצוקותיהם", "יוציאם", "שינוי", "השם", "דכתיב", "(בראשית", "יז,", "טו)", "שרי", "אשתך", "לא", "תקרא", "את", "שמה", "שרי", "כי", "שרה", "שמה", "וכתיב", "וברכתי", "אותה", "וגם", "נתתי", "ממנה", "לך", "בן", "שינוי", "מעשה", "דכתיב", "(יונה", "ג,", "י)", "וירא", "האלהים", "את", "מעשיהם", "וכתיב", "(יונה", "ג,", "י)", "וינחם", "האלהים", "על", "הרעה", "אשר", "דבר", "לעשות", "להם", "ולא", "עשה"]
def paragraph7 : List String := ["וי\"א", "אף", "שינוי", "מקום", "דכתיב", "(בראשית", "יב,", "א)", "ויאמר", "ה'", "אל", "אברם", "לך", "לך", "מארצך", "והדר", "ואעשך", "לגוי", "גדול", "ואידך", "ההוא", "זכותא", "דא\"י", "הוא", "דאהניא", "ליה"]

def words : List String := paragraph6 ++ paragraph7
abbrev tearing (someSay : Bool) : Nat := if someSay then 5 else 4
abbrev moved (p : Person) : Bool := decide (p = «abraham»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 0).take 3 = ["וא\"ר", "יצחק", "ד'"]) else
  if p = «abraham» then decide ((words.drop 95).take 2 = ["אל", "אברם"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 11).take 6 = ["צדקה", "צעקה", "שינוי", "השם", "ושינוי", "מעשה"]) ∧
    (tearing false = 4 ∧ tearing true = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 97).take 3 = ["לך", "לך", "מארצך"]) ∧
    (∀ p : Person, moved p = true → p = «abraham») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.FourThingsTearUpTheDecree
