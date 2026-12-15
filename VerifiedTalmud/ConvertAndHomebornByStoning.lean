import VerifiedTalmud.Catalog
/-! 56a:21–22. A convert or homeborn Jew who blasphemes is stoned, a gentile is killed by the sword. The first flag marks a convert or homeborn Jew, the second blasphemy. Only a convert or homeborn Jew must curse the Name by the Name; a gentile is liable without that condition. The first flag marks a Jew, the second cursing the Name by the Name. -/
namespace Talmud.ConvertAndHomebornByStoning
open Catalog

def paragraph21 : List String := ["ורבי", "מאיר", "האי", "כגר", "כאזרח", "מאי", "עביד", "ליה", "גר", "ואזרח", "בסקילה", "אבל", "עובד", "כוכבים", "בסייף", "סלקא", "דעתך", "אמינא", "הואיל", "ואיתרבו", "איתרבו", "קמ\"ל"]
def paragraph22 : List String := ["ורבי", "יצחק", "נפחא", "אליבא", "דרבנן", "האי", "כגר", "כאזרח", "מאי", "עביד", "ליה", "גר", "ואזרח", "הוא", "דבעינן", "שם", "בשם", "אבל", "עובד", "כוכבים", "לא", "בעינן", "שם", "בשם"]

def words : List String := paragraph21 ++ paragraph22
abbrev stoned (convertOrCitizen blasphemed : Bool) : Bool := convertOrCitizen && blasphemed
abbrev liableRabbis (jew nameByName : Bool) : Bool := nameByName || !jew

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 0).take 2 = ["ורבי", "מאיר"]) else
  if p = «rabbi-yitzhak-nappaha» then decide ((words.drop 22).take 3 = ["ורבי", "יצחק", "נפחא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     (words.drop 8).take 7 = ["גר", "ואזרח", "בסקילה", "אבל", "עובד", "כוכבים", "בסייף"]) ∧
    (stoned false b = false ∧ stoned true true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     (words.drop 33).take 6 = ["גר", "ואזרח", "הוא", "דבעינן", "שם", "בשם"]) ∧
    (liableRabbis true false = false ∧ liableRabbis false n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.ConvertAndHomebornByStoning
