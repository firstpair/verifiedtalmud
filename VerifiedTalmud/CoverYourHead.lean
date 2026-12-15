import VerifiedTalmud.Catalog
/-! 156b:6. Astrologers foretold that her son would be a thief, so she kept his head covered for fear of Heaven and told him to pray. The flags mark a covered head and prayer; with both, the inclination is held back. ר"נ בר יצחק is read as Rav Naḥman bar Yitzḥak, as the English has it. His head uncovered, his inclination overcame him and he bit off a cluster of dates that was not his. Without the covering he is no longer restrained, even when praying. -/
namespace Talmud.CoverYourHead
open Catalog

def words : List String := ["ומדר\"נ", "בר", "יצחק", "נמי", "אין", "מזל", "לישראל", "דאימיה", "דר\"נ", "בר", "יצחק", "אמרי", "לה", "כלדאי", "בריך", "גנבא", "הוה", "לא", "שבקתיה", "גלויי", "רישיה", "אמרה", "ליה", "כסי", "רישיך", "כי", "היכי", "דתיהוו", "עלך", "אימתא", "דשמיא", "ובעי", "רחמי", "לא", "הוה", "ידע", "אמאי", "קאמרה", "ליה", "יומא", "חד", "יתיב", "קא", "גריס", "תותי", "דיקלא", "נפל", "גלימא", "מעילויה", "רישיה", "דלי", "עיניה", "חזא", "לדיקלא", "אלמיה", "יצריה", "סליק", "פסקיה", "לקיבורא", "בשיניה:"]

abbrev restrained (headCovered prays : Bool) : Bool := headCovered && prays

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 8).take 3 = ["דר\"נ", "בר", "יצחק"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 23).take 10 = ["כסי", "רישיך", "כי", "היכי", "דתיהוו", "עלך", "אימתא", "דשמיא", "ובעי", "רחמי"]) ∧
    (restrained true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 46).take 4 = ["נפל", "גלימא", "מעילויה", "רישיה"]) ∧
    (restrained false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CoverYourHead
