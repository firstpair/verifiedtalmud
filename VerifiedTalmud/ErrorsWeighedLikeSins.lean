import VerifiedTalmud.Catalog
/-! 5a:8–11. The first flag marks a deliberate act and the second a master who weighs errors like sins. Under such a master even an error counts. Rav says killing a louse before another, who is disgusted; Shmuel says spitting before him. The flags mark the two acts and which view is taken. -/
namespace Talmud.ErrorsWeighedLikeSins
open Catalog

def paragraph8 : List String := ["אמר", "רבי", "יוחנן", "בן", "זכאי", "אוי", "לנו", "ששקל", "עלינו", "הכתוב", "קלות", "כחמורות"]
def paragraph9 : List String := ["אמר", "ריש", "לקיש", "כל", "המטה", "דינו", "של", "גר", "כאילו", "מטה", "דינו", "של", "מעלה", "שנאמר", "(מלאכי", "ג,", "ה)", "ומטי", "גר", "ומטי", "כתיב", "א\"ר", "חנינא", "בר", "פפא", "כל", "העושה", "דבר", "ומתחרט", "בו", "מוחלין", "לו", "מיד", "שנאמר", "(מלאכי", "ג,", "ה)", "ולא", "יראוני", "הא", "יראוני", "מוחלין", "להם", "מיד"]
def paragraph10 : List String := ["רבי", "יוחנן", "כי", "מטי", "להאי", "קרא", "בכי", "(קהלת", "יב,", "יד)", "כי", "את", "כל", "מעשה", "האלהים", "יביא", "במשפט", "על", "כל", "נעלם", "עבד", "שרבו", "שוקל", "לו", "שגגות", "כזדונות", "תקנה", "יש", "לו"]
def paragraph11 : List String := ["מאי", "על", "כל", "נעלם", "אמר", "רב", "זה", "ההורג", "כינה", "בפני", "חברו", "ונמאס", "בה", "ושמואל", "אמר", "זה", "הרק", "בפני", "חבירו", "ונמאס"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev weighedAsSin (deliberate strictMaster : Bool) := deliberate || strictMaster
abbrev hiddenDeed (killsLouse spits ravView : Bool) := if ravView then killsLouse else spits

def inPassage (p : Person) : Bool :=
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 1).take 4 = ["רבי", "יוחנן", "בן", "זכאי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 12).take 3 = ["אמר", "ריש", "לקיש"]) else
  if p = «rabbi-hanina-b-pappa» then decide ((words.drop 34).take 3 = ["חנינא", "בר", "פפא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 56).take 4 = ["רבי", "יוחנן", "כי", "מטי"]) else
  if p = «rav» then decide ((words.drop 89).take 3 = ["אמר", "רב", "זה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 98).take 3 = ["ושמואל", "אמר", "זה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-hanina-b-pappa» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 78).take 4 = ["שוקל", "לו", "שגגות", "כזדונות"]) ∧
    (weighedAsSin d true = true ∧ weighedAsSin false false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (k s : Bool) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-hanina-b-pappa» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 91).take 5 = ["זה", "ההורג", "כינה", "בפני", "חברו"]) ∧
    (hiddenDeed k s true = k ∧ hiddenDeed k s false = s) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases s <;> decide

end Talmud.ErrorsWeighedLikeSins
