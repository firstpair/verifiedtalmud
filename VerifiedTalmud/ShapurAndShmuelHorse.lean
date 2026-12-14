import VerifiedTalmud.Catalog
/-! 98a:14. Record the speaker and addressee stated in the paragraph. The reply is taken as Shmuel’s, addressed back to the king. The text marks it only by “he said to him.” -/
namespace Talmud.ShapurAndShmuelHorse
open Catalog

def words : List String := ["אמר", "ליה", "שבור", "מלכא", "לשמואל", "אמריתו", "משיח", "על", "חמרא", "אתי", "אישדר", "ליה", "סוסיא", "ברקא", "דאית", "לי", "אמר", "ליה", "מי", "אית", "לך", "בר", "חיור", "גווני"]

abbrev addressee (p : Person) : Option Person := if p = «king-shapur» then some «shmuel-(amora)» else if p = «shmuel-(amora)» then some «king-shapur» else none

def inPassage (p : Person) : Bool :=
  if p = «king-shapur» then decide ((words.drop 2).take 2 = ["שבור", "מלכא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["לשמואל"]) else
  false

theorem textualCase  :
    (inPassage «king-shapur» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 5 = ["אמר", "ליה", "שבור", "מלכא", "לשמואל"] ∧
     (words.drop 6).take 4 = ["משיח", "על", "חמרא", "אתי"]) ∧
    (addressee «king-shapur» = some «shmuel-(amora)») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «king-shapur» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 6 = ["אישדר", "ליה", "סוסיא", "ברקא", "דאית", "לי"] ∧
     (words.drop 18).take 6 = ["מי", "אית", "לך", "בר", "חיור", "גווני"]) ∧
    (addressee «shmuel-(amora)» = some «king-shapur» ∧ addressee «king-shapur» ≠ addressee «shmuel-(amora)») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShapurAndShmuelHorse
