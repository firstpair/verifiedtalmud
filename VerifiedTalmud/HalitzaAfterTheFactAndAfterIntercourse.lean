import VerifiedTalmud.Catalog
/-! 53a:10–11. The flags mark a ruling taught for the outset and a ruling taught after the fact. The mishna says “performed ḥalitza”, after the fact, so it decides nothing about how one should act at first. The flags mark ḥalitza and intercourse. After either one nothing further is effective; the tanna stressed ḥalitza because freeing the yevama to marry is more important to him. -/
namespace Talmud.HalitzaAfterTheFactAndAfterIntercourse
open Catalog

def paragraph10 : List String := ["גט", "לזו", "וחלץ", "לזו:", "לימא", "מסייע", "ליה", "לשמואל", "ותהוי", "תיובתא", "דרב", "יוסף", "מי", "קתני", "חולץ", "חלץ", "קתני", "דיעבד:"]
def paragraph11 : List String := ["חלץ", "וחלץ", "או", "חלץ", "וכו':", "וליתני", "נמי", "אין", "אחר", "ביאה", "כלום", "אביי", "ורבא", "דאמרי", "תרוייהו", "תני", "אין", "אחר", "ביאה", "כלום", "ותנא", "דידן", "התרת", "יבמה", "לשוק", "עדיפא", "ליה:"]

def words : List String := paragraph10 ++ paragraph11
abbrev decidesInitialRule (taughtInitially afterTheFact : Bool) := taughtInitially && !afterTheFact
abbrev nothingAfter (halitza intercourse : Bool) := halitza || intercourse

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 7).take 1 = ["לשמואל"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 10).take 2 = ["דרב", "יוסף"]) else
  if p = «abaye» then decide ((words.drop 29).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 30).take 1 = ["ורבא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 12).take 5 = ["מי", "קתני", "חולץ", "חלץ", "קתני"]) ∧
    (decidesInitialRule t true = false ∧ decidesInitialRule true false = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (h i : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 33).take 5 = ["תני", "אין", "אחר", "ביאה", "כלום"]) ∧
    (nothingAfter true i = true ∧ nothingAfter h true = true ∧ nothingAfter false false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases i <;> decide

end Talmud.HalitzaAfterTheFactAndAfterIntercourse
