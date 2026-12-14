import VerifiedTalmud.Catalog
/-! 78b:12–14. Any that one breaks and no threads of dough are drawn from it. The first flag says it is half-baked, the second that threads are drawn. One might think that a half-baked loaf counts as broken, since the priest takes one whole loaf. Rava teaches that it counts as whole. The first flag says the loaf is unbroken, the second that it is half-baked. -/
namespace Talmud.MatzaNaThanksLoaves
open Catalog

def paragraph12 : List String := ["תנו", "רבנן", "יוצאין", "במצה", "נא", "ובמצה", "העשויה", "באילפס", "מאי", "מצה", "נא", "אמר", "רב", "יהודה", "אמר", "שמואל", "כל", "שפורסה", "ואין", "חוטין", "נמשכין", "הימנה"]
def paragraph13 : List String := ["אמר", "רבא", "וכן", "לענין", "לחמי", "תודה", "פשיטא", "הכא", "לחם", "כתיב", "והכא", "לחם", "כתיב"]
def paragraph14 : List String := ["מהו", "דתימא", "אחד", "אמר", "רחמנא", "שלא", "יטול", "פרוס", "והא", "כמאן", "דפריסא", "דמיא", "קמשמע", "לן"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev acceptableMatza (halfBaked threadsDrawn : Bool) : Bool := !halfBaked || !threadsDrawn
abbrev takenAsWhole (unbroken halfBaked : Bool) : Bool := unbroken

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 11).take 4 = ["אמר", "רב", "יהודה", "אמר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 13).take 4 = ["יהודה", "אמר", "שמואל", "כל"]) else
  if p = «rava» then decide ((words.drop 22).take 3 = ["אמר", "רבא", "וכן"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 16).take 6 = ["כל", "שפורסה", "ואין", "חוטין", "נמשכין", "הימנה"]) ∧
    (acceptableMatza true false = true ∧ acceptableMatza true true = false ∧ acceptableMatza false t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 37).take 6 = ["אחד", "אמר", "רחמנא", "שלא", "יטול", "פרוס"]) ∧
    (takenAsWhole true h = true ∧ takenAsWhole false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.MatzaNaThanksLoaves
