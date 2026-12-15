import VerifiedTalmud.Catalog
/-! 16a:2. Separate the introductory reference from the three successive interruptions. The common opening is followed by a different subject each time. The last report precedes the mourning actions and the response about giving and taking. The judgment follows both. -/
namespace Talmud.JobsThreeInterruptionsAndHisResponse
open Catalog

def words : List String := ["(איוב", "א,", "טז)", "עוד", "זה", "מדבר", "וזה", "בא", "ויאמר", "אש", "אלהים", "וגו", "עוד", "זה", "מדבר", "וזה", "בא", "ויאמר", "כשדים", "שמו", "שלשה", "ראשים", "ויפשטו", "על", "הגמלים", "ויקחום", "וגו'", "עוד", "זה", "מדבר", "וזה", "בא", "ויאמר", "בניך", "ובנותיך", "אוכלים", "ושותים", "יין", "בבית", "אחיהם", "הבכור", "והנה", "רוח", "גדולה", "באה", "מעבר", "המדבר", "ויגע", "בארבע", "פנות", "הבית", "ויפול", "על", "הנערים", "וגו'", "ויקם", "איוב", "ויקרע", "את", "מעילו", "ויגז", "את", "ראשו", "וגו'", "ויאמר", "ערום", "יצאתי", "מבטן", "אמי", "וערום", "אשוב", "שמה", "ה'", "נתן", "וה'", "לקח", "יהי", "שם", "ה'", "מבורך", "בכל", "זאת", "לא", "חטא", "איוב", "ולא", "נתן", "תפלה", "לאלהים"]

abbrev reports73 := words.splitOn "עוד"
abbrev opening73 (n : Nat) := (reports73[n]!).take 5

def inPassage (p : Person) : Bool :=
  if p = «job-of-uz» then decide ((words.drop 56).take 1 = ["איוב"]) else
  false

theorem textualCase  :
    (inPassage «job-of-uz» = true ∧
     (words.drop 3).take 8 = ["עוד", "זה", "מדבר", "וזה", "בא", "ויאמר", "אש", "אלהים"] ∧
     (words.drop 12).take 7 = ["עוד", "זה", "מדבר", "וזה", "בא", "ויאמר", "כשדים"] ∧
     (words.drop 27).take 8 = ["עוד", "זה", "מדבר", "וזה", "בא", "ויאמר", "בניך", "ובנותיך"]) ∧
    (reports73.length = 4 ∧ opening73 1 = opening73 2 ∧ opening73 2 = opening73 3 ∧ reports73[1]![5]? = some "אש" ∧ reports73[2]![5]? = some "כשדים" ∧ reports73[3]![5]? = some "בניך") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «job-of-uz» = true ∧
     (words.drop 55).take 5 = ["ויקם", "איוב", "ויקרע", "את", "מעילו"] ∧
     (words.drop 72).take 4 = ["ה'", "נתן", "וה'", "לקח"] ∧
     (words.drop 80).take 9 = ["בכל", "זאת", "לא", "חטא", "איוב", "ולא", "נתן", "תפלה", "לאלהים"]) ∧
    (words.idxOf "בניך" < words.idxOf "ויקם" ∧ words.idxOf "ויקם" < words.idxOf "לקח" ∧ words.idxOf "לקח" < words.idxOf "חטא" ∧ words.idxOf "חטא" < words.length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JobsThreeInterruptionsAndHisResponse
