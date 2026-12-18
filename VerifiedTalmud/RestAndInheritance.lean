import VerifiedTalmud.Catalog
/-! 119b:1–2. Rest and inheritance. Rest from conquest. -/
namespace Talmud.RestAndInheritance
open Catalog

def paragraph1 : List String := ["שילה", "נחלה", "זו", "ירושלים", "אי", "נמי", "איפכא", "היינו", "דכתיב", "(דברים", "יב,", "ט)", "אל", "המנוחה", "ואל", "הנחלה", "אלא", "למאן", "דאמר", "זו", "וזו", "שילה", "או", "זו", "וזו", "ירושלים", "מנוחה", "נחלה", "מיבעי", "ליה", "קשיא"]
def paragraph2 : List String := ["בשלמא", "למ\"ד", "זו", "וזו", "שילה", "מנוחה", "דנחו", "מכיבוש", "נחלה", "(זו)", "דפלגו", "התם", "נחלות", "דכתיב", "(יהושע", "יח,", "י)", "ויחלק", "להם", "יהושע", "ויפל", "להם", "גורל", "בשילה", "על", "פי", "ה'"]

def words : List String := paragraph1 ++ paragraph2
abbrev places3193 (shimon : Bool) : List String := if shimon then ["Shiloh","Shiloh"] else ["Shiloh","Jerusalem"]

theorem textualCase  :
    ((words.drop 12).take 4 = ["אל", "המנוחה", "ואל", "הנחלה"]) ∧
    (places3193 false = ["Shiloh","Jerusalem"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 31).take 8 = ["בשלמא", "למ\"ד", "זו", "וזו", "שילה", "מנוחה", "דנחו", "מכיבוש"]) ∧
    (places3193 true = ["Shiloh","Shiloh"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RestAndInheritance
