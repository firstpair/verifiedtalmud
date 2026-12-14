import VerifiedTalmud.Catalog
/-! 45b:4–7. Outcome 0 is burning, 1 interring and 2 reading. Burning follows the view that a gentile’s unspecified intent is for idolatry. Interring follows the teaching of Rav Hamnuna son of Rava of Pashronya, who has no catalog entry, that only one who binds phylacteries may write. The one that lets scrolls be bought from gentiles anywhere, provided they are written according to their laws. -/
namespace Talmud.ScrollWrittenByAGentile
open Catalog

def paragraph4 : List String := ["ספר", "תורה", "שכתבו", "עובד", "כוכבים", "תני", "חדא", "ישרף", "ותניא", "אידך", "יגנז", "ותניא", "אידך", "קורין", "בו"]
def paragraph5 : List String := ["לא", "קשיא", "הא", "דתניא", "ישרף", "ר\"א", "היא", "דאמר", "סתם", "מחשבת", "עובד", "כוכבים", "לעבודת", "כוכבים"]
def paragraph6 : List String := ["והא", "דתניא", "יגנז", "האי", "תנא", "הוא", "דתני", "רב", "המנונא", "בריה", "דרבא", "מפשרוניא", "ס\"ת", "תפלין", "ומזוזות", "שכתבן", "(מין)", "ומסור", "עובד", "כוכבים", "ועבד", "אשה", "וקטן", "וכותי", "וישראל", "מומר", "פסולין", "שנאמר", "(דברים", "יא,", "יח)", "וקשרתם", "וכתבתם", "כל", "שישנו", "בקשירה", "ישנו", "בכתיבה", "וכל", "שאינו", "בקשירה", "אינו", "בכתיבה"]
def paragraph7 : List String := ["והא", "דתניא", "קורין", "בו", "האי", "תנא", "הוא", "דתניא", "לוקחין", "ספרים", "מן", "העובדי", "כוכבים", "בכל", "מקום", "ובלבד", "שיהיו", "כתובין", "כהלכתן", "ומעשה", "בעובד", "כוכבים", "אחד", "בצידן", "שהיה", "כותב", "ספרים", "והתיר", "רשב\"ג", "ליקח", "ממנו"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev fate (presumedIdolatrous writerMustBind writtenProperly : Bool) : Nat := if presumedIdolatrous then 0 else if writerMustBind then 1 else if writtenProperly then 2 else 1

theorem textualCase (b p : Bool) :
    ((words.drop 7).take 1 = ["ישרף"] ∧
     (words.drop 10).take 1 = ["יגנז"] ∧
     (words.drop 13).take 2 = ["קורין", "בו"]) ∧
    (fate true b p = 0 ∧ fate false true p = 1) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases p <;> decide

theorem consequence (i : Bool) :
    ((words.drop 80).take 11 = ["לוקחין", "ספרים", "מן", "העובדי", "כוכבים", "בכל", "מקום", "ובלבד", "שיהיו", "כתובין", "כהלכתן"]) ∧
    (fate false false true = 2 ∧ fate false false false = 1 ∧ fate i true true = (if i then 0 else 1)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.ScrollWrittenByAGentile
