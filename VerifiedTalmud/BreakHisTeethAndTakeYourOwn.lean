import VerifiedTalmud.Catalog
/-! 27b:16. The first flag marks entering secretly, the second taking openly. One may not enter secretly, lest he appear a thief. Ben Bag Bag is entered as yochanan-ben-bag-bag; Rav Kahana, who cites him, is left unnamed until the catalog separates the Rav Kahana entries. The flags are as before. He takes it openly, even by force, saying he takes what is his. -/
namespace Talmud.BreakHisTeethAndTakeYourOwn
open Catalog

def words : List String := ["מתיב", "רב", "כהנא", "בן", "בג", "בג", "אומר", "אל", "תיכנס", "לחצר", "חברך", "ליטול", "את", "שלך", "שלא", "ברשות", "שמא", "תראה", "עליו", "כגנב", "אלא", "שבור", "את", "שיניו", "ואמור", "לו", "שלי", "אני", "נוטל"]

abbrev mayTake (secretly openly : Bool) : Bool := !secretly && openly

def inPassage (p : Person) : Bool :=
  if p = «yochanan-ben-bag-bag» then decide ((words.drop 3).take 4 = ["בן", "בג", "בג", "אומר"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «yochanan-ben-bag-bag» = true ∧
     (words.drop 7).take 9 = ["אל", "תיכנס", "לחצר", "חברך", "ליטול", "את", "שלך", "שלא", "ברשות"]) ∧
    (mayTake true o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «yochanan-ben-bag-bag» = true ∧
     (words.drop 21).take 8 = ["שבור", "את", "שיניו", "ואמור", "לו", "שלי", "אני", "נוטל"]) ∧
    (mayTake false o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.BreakHisTeethAndTakeYourOwn
