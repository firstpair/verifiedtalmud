import VerifiedTalmud.Catalog
/-! 90b:5. The flags record the two feared cases, eating it alive and eating it after it dies. The Gemara replaces the first reason with the fear that the locust dies and is then eaten. -/
namespace Talmud.LocustEatenAliveOrDead
open Catalog

def words : List String := ["ר'", "יהודה", "אומר", "אף", "המוציא", "כו':", "ותנא", "קמא", "סבר", "לא", "מאי", "טעמא", "דילמא", "אכיל", "ליה", "אי", "הכי", "טהור", "נמי", "דהא", "רב", "כהנא", "הוה", "קאים", "קמיה", "דרב", "והוה", "קמעבר", "שושיבא", "אפומיה", "אמר", "ליה", "שקליה", "דלא", "לימרו", "מיכל", "קאכיל", "ליה", "וקעבר", "משום", "(ויקרא", "יא,", "מג)", "בל", "תשקצו", "את", "נפשותיכם", "אלא", "דילמא", "מיית", "ואכיל", "ליה", "ורבי", "יהודה", "אי", "מיית", "קטן", "מיספד", "ספיד", "ליה:"]

abbrev worry (live dead : Bool) := live || dead

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 4 = ["יהודה", "אומר", "אף", "המוציא"]) else
  if p = «rav» then decide ((words.drop 24).take 2 = ["קמיה", "דרב"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav» = true ∧
     (words.drop 12).take 3 = ["דילמא", "אכיל", "ליה"]) ∧
    (worry a false = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav» = true ∧
     (words.drop 47).take 5 = ["אלא", "דילמא", "מיית", "ואכיל", "ליה"]) ∧
    (worry false d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.LocustEatenAliveOrDead
