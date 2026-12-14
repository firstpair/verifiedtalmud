import VerifiedTalmud.Catalog
/-! 61b:7–9. Record only the immediate source named for each transmitter. The ruling follows Rabbi Shimon, who is not modeled here. A true flag means the slave was the one tied to the stack. The other arrangement has the kid tied and the slave nearby. -/
namespace Talmud.ShmuelRulingAndBoundKid
open Catalog

def paragraph7 : List String := ["אמר", "רב", "יוסף", "אמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כר'", "שמעון", "וכן", "אמר", "רב", "נחמן", "אמר", "שמואל", "הלכה", "כר\"ש:"]
def paragraph8 : List String := ["מתני׳", "המדליק", "את", "הגדיש", "והיו", "בו", "כלים", "ודלקו", "ר\"י", "אומר", "משלם", "מה", "שבתוכו", "וחכ\"א", "אינו", "משלם", "אלא", "גדיש", "של", "חטין", "או", "של", "שעורין"]
def paragraph9 : List String := ["היה", "גדי", "כפות", "לו", "ועבד", "סמוך", "לו", "ונשרף", "עמו", "חייב", "עבד", "כפות", "לו", "וגדי", "סמוך", "לו", "ונשרף", "עמו", "פטור"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev source (p : Person) : Option Person := if p = «rav-yehudah-b-yechezkel» then some «shmuel-(amora)» else if p = «rav-nachman-b-yaakov» then some «shmuel-(amora)» else none
abbrev liable (slaveBound : Bool) := !slaveBound

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 2).take 1 = ["יוסף"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 5).take 1 = ["יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 7).take 1 = ["שמואל"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 14).take 1 = ["נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 3).take 5 = ["אמר", "רב", "יהודה", "אמר", "שמואל"] ∧
     (words.drop 11).take 6 = ["וכן", "אמר", "רב", "נחמן", "אמר", "שמואל"]) ∧
    (source «rav-yehudah-b-yechezkel» = source «rav-nachman-b-yaakov» ∧ source «rav-yehudah-b-yechezkel» = some «shmuel-(amora)») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 42).take 10 = ["היה", "גדי", "כפות", "לו", "ועבד", "סמוך", "לו", "ונשרף", "עמו", "חייב"] ∧
     (words.drop 52).take 9 = ["עבד", "כפות", "לו", "וגדי", "סמוך", "לו", "ונשרף", "עמו", "פטור"]) ∧
    (liable s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ShmuelRulingAndBoundKid
