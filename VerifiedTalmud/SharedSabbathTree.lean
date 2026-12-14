import VerifiedTalmud.Catalog
/-! 51a:3–4. The flags record whether each traveler recognizes the place. Rabba names the tree. At least one must recognize the place, and the other entrusts his Sabbath residence to him. -/
namespace Talmud.SharedSabbathTree
open Catalog

def paragraph3 : List String := ["רבה", "ורב", "יוסף", "הוו", "קא", "אזלי", "באורחא", "א\"ל", "רבה", "לרב", "יוסף", "תהא", "שביתתנו", "תותי", "דיקלא", "דסביל", "אחוה", "ואמרי", "לה", "תותי", "דיקלא", "דפריק", "מריה", "מכרגא"]
def paragraph4 : List String := ["(ידע", "ליה", "מר)", "א\"ל", "לא", "ידענא", "ליה", "אמר", "ליה", "סמוך", "עלי", "דתניא", "ר'", "יוסי", "אומר", "אם", "היו", "שנים", "אחד", "מכיר", "ואחד", "שאינו", "מכיר", "זה", "שאינו", "מכיר", "מוסר", "שביתתו", "למכיר", "זה", "שמכיר", "אומר", "תהא", "שביתתנו", "במקום", "פלוני"]

def words : List String := paragraph3 ++ paragraph4
abbrev canDesignate (a b : Bool) := a || b

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 1 = ["רבה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 9).take 2 = ["לרב", "יוסף"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 37).take 1 = ["יוסי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 11).take 6 = ["תהא", "שביתתנו", "תותי", "דיקלא", "דסביל", "אחוה"]) ∧
    (canDesignate true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 42).take 11 = ["אחד", "מכיר", "ואחד", "שאינו", "מכיר", "זה", "שאינו", "מכיר", "מוסר", "שביתתו", "למכיר"]) ∧
    (canDesignate a b = true ↔ a = true ∨ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SharedSabbathTree
