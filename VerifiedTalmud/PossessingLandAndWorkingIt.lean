import VerifiedTalmud.Catalog
/-! 58b:23–24. Encode Elazar’s only as a necessary condition. Keep the separate bread condition satisfied. Read the abbreviation as Reish Lakish. In his homily the positive and negative clauses together tie plenty to devoted labor. -/
namespace Talmud.PossessingLandAndWorkingIt
open Catalog

def paragraph23 : List String := ["וא\"ר", "אלעזר", "לא", "נתנה", "קרקע", "אלא", "לבעלי", "זרועות", "שנאמר", "ואיש", "זרוע", "לו", "הארץ"]
def paragraph24 : List String := ["ואר\"ל", "מאי", "דכתיב", "(משלי", "יב,", "יא)", "עובד", "אדמתו", "ישבע", "לחם", "אם", "עושה", "אדם", "עצמו", "כעבד", "לאדמה", "ישבע", "לחם", "ואם", "לאו", "לא", "ישבע", "לחם"]

def words : List String := paragraph23 ++ paragraph24
abbrev compatible (land strong devoted plenty : Bool) := (!land || strong) && (devoted == plenty)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 1 = ["אלעזר"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 13).take 1 = ["ואר\"ל"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 2).take 6 = ["לא", "נתנה", "קרקע", "אלא", "לבעלי", "זרועות"]) ∧
    (compatible l true true true = true ∧ compatible true false true true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (d p : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 23).take 13 = ["אם", "עושה", "אדם", "עצמו", "כעבד", "לאדמה", "ישבע", "לחם", "ואם", "לאו", "לא", "ישבע", "לחם"]) ∧
    (compatible true true d p = true ↔ d = p) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases p <;> decide

end Talmud.PossessingLandAndWorkingIt
