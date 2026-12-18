import VerifiedTalmud.Catalog
/-! 6a:19–21. The flags say whether he used his right hand and whether the handful is outsized or lacking. Only one neither outsized nor lacking. -/
namespace Talmud.LeftHandAndOutsizedHandful
open Catalog

def paragraph19 : List String := ["מתני׳", "אחד", "מנחת", "חוטא", "ואחד", "כל", "המנחות", "שקמצן", "זר", "אונן", "טבול", "יום", "מחוסר", "בגדים", "מחוסר", "כיפורים", "שלא", "רחץ", "ידיו", "ורגליו", "ערל", "טמא", "יושב", "עומד", "על", "גבי", "כלים", "על", "גבי", "בהמה", "ע\"ג", "רגלי", "חבירו", "פסול"]
def paragraph20 : List String := ["קמץ", "בשמאל", "פסול", "בן", "בתירא", "אומר", "יחזיר", "ויחזור", "ויקמוץ", "בימין"]
def paragraph21 : List String := ["קמץ", "ועלה", "בידו", "צרור", "או", "גרגר", "מלח", "או", "קורט", "של", "לבונה", "פסול", "מפני", "שאמרו", "הקומץ", "היתר", "והחסר", "פסול", "ואיזהו", "היתר", "שקמצו", "מבורץ", "וחסר", "שקמצו", "בראשי", "אצבעותיו:"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev fit2229 (right outsized lacking : Bool) := right && !outsized && !lacking

theorem textualCase  :
    ((words.drop 34).take 3 = ["קמץ", "בשמאל", "פסול"]) ∧
    (fit2229 false false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o l : Bool) :
    ((words.drop 58).take 4 = ["הקומץ", "היתר", "והחסר", "פסול"]) ∧
    (fit2229 true o l = true ↔ o = false ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases l <;> decide

end Talmud.LeftHandAndOutsizedHandful
