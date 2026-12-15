import VerifiedTalmud.Catalog
/-! 5b:14. On the fourteenth and the fifteenth, since he was unsure whether it was walled from Joshua’s time: two days. Ḥizkiya is taken to be the Amora Ḥizkiya son of Rabbi Ḥiyya, who lived in Tiberias. One side had the sea as its wall. The first flag marks walls on the land sides, the second the sea serving as the wall. -/
namespace Talmud.HezekiahReadInTiberiasTwice
open Catalog

def words : List String := ["גופא", "חזקיה", "קרי", "בטבריא", "בארביסר", "ובחמיסר", "מספקא", "ליה", "אי", "מוקפת", "חומה", "מימות", "יהושע", "בן", "נון", "היא", "אי", "לא", "ומי", "מספקא", "ליה", "מלתא", "דטבריא", "והכתיב", "(יהושע", "יט,", "לה)", "וערי", "מבצר", "הצדים", "צר", "וחמת", "רקת", "וכנרת", "וקיימא", "לן", "רקת", "זו", "טבריא", "היינו", "טעמא", "דמספקא", "ליה", "משום", "דחד", "גיסא", "שורא", "דימא", "הות"]

abbrev readingDays (doubtWalled : Bool) : Nat := if doubtWalled then 2 else 1
abbrev doubtful (landWalls seaAsWall : Bool) : Bool := landWalls && seaAsWall

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 1).take 1 = ["חזקיה"]) else
  false

theorem textualCase  :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 1).take 5 = ["חזקיה", "קרי", "בטבריא", "בארביסר", "ובחמיסר"]) ∧
    (readingDays true = 2 ∧ readingDays false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 43).take 6 = ["משום", "דחד", "גיסא", "שורא", "דימא", "הות"]) ∧
    (doubtful true true = true ∧ doubtful w false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.HezekiahReadInTiberiasTwice
