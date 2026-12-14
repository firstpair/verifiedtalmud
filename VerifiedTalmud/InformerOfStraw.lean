import VerifiedTalmud.Catalog
/-! 117a:18–20. Rav forbade him twice to show the straw, and he twice insisted he would. Under the earlier rulers bloodshed was not pursued; under the present ones a killing is prosecuted. Rav Kahana has several namesakes in the catalog and is not linked. He is to refrain from challenging Rabbi Yoḥanan for seven years. -/
namespace Talmud.InformerOfStraw
open Catalog

def paragraph18 : List String := ["ההוא", "גברא", "דהוה", "בעי", "אחוויי", "אתיבנא", "דחבריה", "אתא", "לקמיה", "דרב", "א\"ל", "לא", "תחוי", "ולא", "תחוי", "א\"ל", "מחוינא", "ומחוינא", "יתיב", "רב", "כהנא", "קמיה", "דרב", "שמטיה", "לקועיה", "מיניה"]
def paragraph19 : List String := ["קרי", "רב", "עילויה", "(ישעיהו", "נא,", "כ)", "בניך", "עולפו", "שכבו", "בראש", "כל", "חוצות", "כתוא", "מכמר", "מה", "תוא", "זה", "כיון", "שנפל", "במכמר", "אין", "מרחמין", "עליו", "אף", "ממון", "של", "ישראל", "כיון", "שנפל", "ביד", "עובדי", "כוכבים", "אין", "מרחמין", "עליו"]
def paragraph20 : List String := ["א\"ל", "רב", "כהנא", "עד", "האידנא", "הוו", "פרסאי", "דלא", "קפדי", "אשפיכות", "דמים", "והשתא", "איכא", "יוונאי", "דקפדו", "אשפיכות", "דמים", "ואמרי", "מרדין", "מרדין", "קום", "סק", "לארעא", "דישראל", "וקביל", "עלך", "דלא", "תקשי", "לרבי", "יוחנן", "שבע", "שנין"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev defiant (warned insists : Bool) := warned && insists
abbrev prosecuted (greekRule killed : Bool) := greekRule && killed

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 8).take 2 = ["לקמיה", "דרב"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 89).take 2 = ["לרבי", "יוחנן"]) else
  false

theorem textualCase (w i : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 4 = ["לא", "תחוי", "ולא", "תחוי"] ∧
     (words.drop 16).take 2 = ["מחוינא", "ומחוינא"]) ∧
    (defiant w i = true ↔ w = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases i <;> decide

theorem consequence (g k : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 72).take 6 = ["והשתא", "איכא", "יוונאי", "דקפדו", "אשפיכות", "דמים"]) ∧
    (prosecuted g k = true ↔ g = true ∧ k = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases k <;> decide

end Talmud.InformerOfStraw
