import VerifiedTalmud.Catalog
/-! 58b:12. The baraita at 58b:11 has Rabbi Meir validate betrothal that takes effect later. Reish Lakish at 58b:9 reads the mishna through the principle that a person does not speak for naught. A source proves the view if it is explicit or admits no alternative reading. Hold Reish Lakish’s alternative fixed. The conclusion about Rabbi Meir then rests on the baraita alone. -/
namespace Talmud.TheBaraitaButNotTheMishna
open Catalog

def words : List String := ["מההיא", "אין", "מהא", "ליכא", "למשמע", "מינה:"]

def context58bp9 : List String := ["ופליגא", "דריש", "לקיש", "דאמר", "ריש", "לקיש", "לא", "תימא", "טעמא", "דרבי", "מאיר", "משום", "דקסבר", "אדם", "מקדיש", "דבר", "שלא", "בא", "לעולם", "אלא", "טעמא", "דרבי", "מאיר", "מתוך", "שיכול", "לכופה", "למעשה", "ידיה", "נעשה", "כאומר", "לה", "יקדשו", "ידיך", "לעושיהם"]
def context58bp11 : List String := ["וסבר", "רבי", "מאיר", "אין", "אדם", "מקדיש", "דבר", "שלא", "בא", "לעולם", "והתניא", "האומר", "לאשה", "הרי", "את", "מקודשת", "לי", "לאחר", "שאתגייר", "או", "לאחר", "שתתגיירי", "לאחר", "שאשתחרר", "לאחר", "שתשתחררי", "לאחר", "שימות", "בעליך", "או", "שתמות", "אחותיך", "או", "לאחר", "שיחלוץ", "ליך", "יבמיך", "רבי", "מאיר", "אומר", "מקודשת"]
abbrev shows2144 (baraita alternative : Bool) := baraita || !alternative
def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((context58bp9.drop 4).take 2 = ["ריש", "לקיש"]) else
  if p = «rabbi-meir» then decide ((context58bp11.drop 37).take 4 = ["רבי", "מאיר", "אומר", "מקודשת"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 6 = ["מההיא", "אין", "מהא", "ליכא", "למשמע", "מינה:"]) ∧
    (shows2144 true a = true ∧ (shows2144 false a = true ↔ a = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 2).take 4 = ["מהא", "ליכא", "למשמע", "מינה:"]) ∧
    (shows2144 b true = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TheBaraitaButNotTheMishna
