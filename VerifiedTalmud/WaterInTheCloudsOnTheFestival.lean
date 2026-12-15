import VerifiedTalmud.Catalog
/-! 46a:1–2. The first flag marks water that came into being on the Festival, the second water always in motion. If it is new, it is forbidden as nolad. The flags are as before. Water in the clouds is constantly moving, so it acquires no residence, like flowing rivers that are “like the feet of all”. -/
namespace Talmud.WaterInTheCloudsOnTheFestival
open Catalog

def paragraph1 : List String := ["כל", "שכן", "דהוו", "להו", "נולד", "דאסירי"]
def paragraph2 : List String := ["אלא", "מיא", "בעבים", "מינד", "ניידי", "השתא", "דאתית", "להכי", "אוקיינוס", "נמי", "לא", "ליקשו", "לך", "מיא", "באוקיינוס", "נמי", "מינד", "ניידי", "ותניא", "נהרות", "המושכין", "ומעיינות", "הנובעין", "הרי", "הן", "כרגלי", "כל", "אדם"]

def words : List String := paragraph1 ++ paragraph2
abbrev waterPermitted (nolad inMotion : Bool) : Bool := !nolad && inMotion

theorem textualCase (m : Bool) :
    ((words.drop 0).take 6 = ["כל", "שכן", "דהוו", "להו", "נולד", "דאסירי"]) ∧
    (waterPermitted true m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    ((words.drop 7).take 4 = ["מיא", "בעבים", "מינד", "ניידי"]) ∧
    (waterPermitted false m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.WaterInTheCloudsOnTheFestival
