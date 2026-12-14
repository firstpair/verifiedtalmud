import VerifiedTalmud.Catalog
/-! 95b:2–3. Use word offsets across the two paragraphs to distinguish the elder’s opening question from the later report about Rabbi Shimon. The two threshold descriptions occur in distinct reports. This order check does not identify the two measures. -/
namespace Talmud.ZeiraPerforationReports
open Catalog

def paragraph2 : List String := ["בעא", "מיניה", "ההוא", "סבא", "מרבי", "זירא", "שורש", "כנגד", "נקב", "מה", "לי", "א\"ר", "שמעון", "אישתיק", "ולא", "אמר", "ליה", "ולא", "מידי", "זימנא", "חדא", "אשכחיה", "דיתיב", "וקאמר", "ומודה", "ר\"ש", "שאם", "ניקב", "בכדי", "טהרתו", "א\"ל", "השתא", "שורש", "כנגד", "נקב", "בעאי", "מינך", "ולא", "אמרת", "לי", "ולא", "מידי", "ניקב", "בכדי", "טהרתו", "מיבעיא"]
def paragraph3 : List String := ["אמר", "אביי", "ואי", "איתמר", "להא", "דרבי", "זירא", "הכי", "הוא", "דאיתמר", "ומודה", "רבי", "שמעון", "שאם", "ניקב", "למטה", "מרביעית"]

def words : List String := paragraph2 ++ paragraph3
def questionAt : Nat := 6
def reportAt : Nat := 24
def revisionAt : Nat := 46

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 5).take 1 = ["זירא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 12).take 1 = ["שמעון"]) else
  if p = «abaye» then decide ((words.drop 47).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 6).take 3 = ["שורש", "כנגד", "נקב"] ∧
     (words.drop 24).take 6 = ["ומודה", "ר\"ש", "שאם", "ניקב", "בכדי", "טהרתו"]) ∧
    (questionAt < reportAt) := by
  refine ⟨by decide, ?_⟩
  unfold questionAt reportAt
  decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 46).take 2 = ["אמר", "אביי"] ∧
     (words.drop 56).take 7 = ["ומודה", "רבי", "שמעון", "שאם", "ניקב", "למטה", "מרביעית"]) ∧
    (reportAt < revisionAt ∧ revisionAt < 61) := by
  refine ⟨by decide, ?_⟩
  unfold reportAt revisionAt
  decide

end Talmud.ZeiraPerforationReports
