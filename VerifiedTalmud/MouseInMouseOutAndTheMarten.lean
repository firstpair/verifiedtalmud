import VerifiedTalmud.Catalog
/-! 10b:6–8. The first flag marks the same colour going in and out, the second that both animals are mice. With different colours the one that left is surely not the same mouse; the question is whether it snatched the bread. The first flag marks the mouse found in the marten’s mouth, the second the bread there. Had the marten taken it from the mouse, the mouse would be in its mouth; without it the bread may be another loaf. -/
namespace Talmud.MouseInMouseOutAndTheMarten
open Catalog

def paragraph6 : List String := ["אם", "תמצא", "לומר", "היינו", "האי", "דעל", "והיינו", "האי", "דנפק", "עכבר", "לבן", "נכנס", "וככר", "בפיו", "ועכבר", "שחור", "יוצא", "וככר", "בפיו", "מהו", "האי", "ודאי", "אחרינא", "הוא", "או", "דילמא", "ארמויי", "ארמיה", "מיניה"]
def paragraph7 : List String := ["ואת\"ל", "עכברים", "לא", "שקלי", "מהדדי", "עכבר", "נכנס", "וככר", "בפיו", "וחולדה", "יוצאה", "וככר", "בפיה", "מהו", "חולדה", "ודאי", "מעכבר", "שקלתיה", "או", "דילמא", "אחרינא", "הוא", "דאם", "איתא", "דמעכבר", "שקלתיה", "עכבר", "בפיה", "הוה", "משתכח"]
def paragraph8 : List String := ["ואת\"ל", "אם", "איתא", "דמעכבר", "שקלתיה", "עכבר", "בפיה", "הוה", "משתכח", "עכבר", "נכנס", "וככר", "בפיו", "וחולדה", "יוצאה", "וככר", "ועכבר", "בפי", "חולדה", "מהו", "הכא", "ודאי", "איהו", "הוא", "או", "דילמא", "אם", "איתא", "דאיהו", "ניהו", "ככר", "בפי", "עכבר", "משתכח", "הוה", "בעי", "אישתכוחי", "או", "דילמא", "משום", "ביעתותא", "הוא", "נפל", "ושקלתיה", "תיקו"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev sameMouse (sameColor : Bool) (mice : Bool) : Bool := sameColor && mice
abbrev martenTookFromMouse (mouseInMouth breadInMouth : Bool) : Bool := mouseInMouth && breadInMouth

theorem textualCase (m : Bool) :
    ((words.drop 9).take 8 = ["עכבר", "לבן", "נכנס", "וככר", "בפיו", "ועכבר", "שחור", "יוצא"]) ∧
    (sameMouse false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (b : Bool) :
    ((words.drop 43).take 4 = ["חולדה", "ודאי", "מעכבר", "שקלתיה"]) ∧
    (martenTookFromMouse false b = false ∧ martenTookFromMouse true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.MouseInMouseOutAndTheMarten
