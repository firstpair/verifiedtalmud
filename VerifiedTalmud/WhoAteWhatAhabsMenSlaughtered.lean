import VerifiedTalmud.Catalog
/-! 4b:18–19. From “if a ruler hearkens to falsehood all his servants are wicked” it follows that the servants of one who hearkens to truth are righteous. The flags mark meat slaughtered by one’s own men and righteous servants; either suffices. Perhaps what Ahab’s men slaughtered Ahab and his men ate, and what Jehoshaphat’s men slaughtered Jehoshaphat and his men ate. Then Jehoshaphat ate only from his own men, whatever Ahab’s servants were. -/
namespace Talmud.WhoAteWhatAhabsMenSlaughtered
open Catalog

def paragraph18 : List String := ["לא", "סלקא", "דעתך", "מדמושל", "מקשיב", "על", "דבר", "שקר", "כל", "משרתיו", "רשעים", "הא", "לדבר", "אמת", "משרתיו", "צדיקים"]
def paragraph19 : List String := ["ודלמא", "זבוח", "גברי", "דאחאב", "אכל", "אחאב", "וגבריה", "זבוח", "גברי", "דיהושפט", "אכל", "יהושפט", "וגבריה"]

def words : List String := paragraph18 ++ paragraph19
abbrev permittedFor (ownMen servantsRighteous : Bool) : Bool := ownMen || servantsRighteous

def inPassage (p : Person) : Bool :=
  if p = «ahab» then decide ((words.drop 19).take 1 = ["דאחאב"]) else
  if p = «yehoshafat» then decide ((words.drop 25).take 3 = ["דיהושפט", "אכל", "יהושפט"]) else
  false

theorem textualCase  :
    (inPassage «ahab» = true ∧
     inPassage «yehoshafat» = true ∧
     (words.drop 11).take 5 = ["הא", "לדבר", "אמת", "משרתיו", "צדיקים"]) ∧
    (permittedFor false true = true ∧ permittedFor false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «ahab» = true ∧
     inPassage «yehoshafat» = true ∧
     (words.drop 23).take 6 = ["זבוח", "גברי", "דיהושפט", "אכל", "יהושפט", "וגבריה"]) ∧
    (permittedFor true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.WhoAteWhatAhabsMenSlaughtered
