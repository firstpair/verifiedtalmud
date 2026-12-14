import VerifiedTalmud.Catalog
/-! 4a:11–12. The number counts years of exemption from the tax; the flag marks the praise that he is a great man. Thirteen years were remitted. The flags mark praise for tannaitic teaching and a question on a verse. Rabbi Abbahu praised his knowledge of baraitot, not of verses, so failing on a verse does not belie the praise. -/
namespace Talmud.RavSafraAndTheVerseInAmos
open Catalog

def paragraph11 : List String := ["משתבח", "להו", "ר'", "אבהו", "למיני", "ברב", "ספרא", "דאדם", "גדול", "הוא", "שבקו", "ליה", "מיכסא", "דתליסר", "שנין", "יומא", "חד", "אשכחוהו", "אמרו", "ליה", "כתיב", "(עמוס", "ג,", "ב)", "רק", "אתכם", "ידעתי", "מכל", "משפחות", "האדמה", "על", "כן", "אפקוד", "עליכם", "את", "כל", "עונותיכם", "מאן", "דאית", "ליה", "סיסיא", "ברחמיה", "מסיק", "ליה", "אישתיק", "ולא", "אמר", "להו", "ולא", "מידי", "רמו", "ליה", "סודרא", "בצואריה", "וקא", "מצערו", "ליה"]
def paragraph12 : List String := ["אתא", "רבי", "אבהו", "אשכחינהו", "אמר", "להו", "אמאי", "מצעריתו", "ליה", "אמרו", "ליה", "ולאו", "אמרת", "לן", "דאדם", "גדול", "הוא", "[ולא", "ידע", "למימר", "לן", "פירושא", "דהאי", "פסוקא]", "אמר", "להו", "אימר", "דאמרי", "לכו", "בתנאי", "בקראי", "מי", "אמרי", "לכו"]

def words : List String := paragraph11 ++ paragraph12
abbrev exemption (years : Nat) (praisedGreat : Bool) : Nat := if praisedGreat then years else 0
abbrev expectedToAnswer (praisedInTeachings questionOnVerse : Bool) := praisedInTeachings && !questionOnVerse

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 2).take 2 = ["ר'", "אבהו"]) else
  if p = «rav-safra» then decide ((words.drop 5).take 2 = ["ברב", "ספרא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rav-safra» = true ∧
     (words.drop 12).take 3 = ["מיכסא", "דתליסר", "שנין"]) ∧
    (exemption 13 true = 13 ∧ exemption 13 false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rav-safra» = true ∧
     (words.drop 86).take 5 = ["בתנאי", "בקראי", "מי", "אמרי", "לכו"]) ∧
    (expectedToAnswer true true = false ∧ expectedToAnswer true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavSafraAndTheVerseInAmos
