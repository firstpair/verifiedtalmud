import VerifiedTalmud.Catalog
/-! 66a:11–12. The flag marks hearing the Name from the High Priest. They knelt, bowed and fell on their faces: three acts. The first flag marks a priest, the second an Israelite. Rabbi Yosei tells that Arsela led it, and he was an Israelite, so a non-priest is fit. -/
namespace Talmud.ArselaLedTheGoat
open Catalog

def paragraph11 : List String := ["והכהנים", "והעם", "העומדים", "בעזרה", "כשהיו", "שומעים", "שם", "המפורש", "שהוא", "יוצא", "מפי", "כהן", "גדול", "היו", "כורעים", "ומשתחוים", "ונופלים", "על", "פניהם", "ואומרים", "ברוך", "שם", "כבוד", "מלכותו", "לעולם", "ועד", "מסרו", "למי", "שהיה", "מוליכו", "הכל", "כשרין", "להוליכו", "אלא", "שעשו", "הכהנים", "גדולים", "קבע", "ולא", "היו", "מניחין", "את", "ישראל", "להוליכו"]
def paragraph12 : List String := ["אמר", "רבי", "יוסי", "מעשה", "והוליכו", "ערסלא", "וישראל", "היה", "וכבש", "עשו", "לו", "מפני", "הבבליים", "שהיו", "מתלשים", "בשערו", "ואומרים", "לו", "טול", "וצא", "טול", "וצא"]

def words : List String := paragraph11 ++ paragraph12
abbrev responses (heardName : Bool) : Nat := if heardName then 3 else 0
abbrev leaderFit (priest israelite : Bool) : Bool := priest || israelite

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 44).take 3 = ["אמר", "רבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 13).take 6 = ["היו", "כורעים", "ומשתחוים", "ונופלים", "על", "פניהם"]) ∧
    (responses true = 3 ∧ responses false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 48).take 4 = ["והוליכו", "ערסלא", "וישראל", "היה"]) ∧
    (leaderFit false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ArselaLedTheGoat
