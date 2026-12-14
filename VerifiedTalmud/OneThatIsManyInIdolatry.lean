import VerifiedTalmud.Catalog
/-! 62a:19–21. The first flag marks knowing that idol worship is forbidden, the second knowing that these rites are forbidden. One who knew the prohibition but not the rites is liable for each rite. When he was unaware that it was idol worship but knew the rites; the Gemara then asks how such unawareness can arise. -/
namespace Talmud.OneThatIsManyInIdolatry
open Catalog

def paragraph19 : List String := ["אחת", "שהיא", "הנה", "זדון", "עבודת", "כוכבים", "ושגגת", "עבודות", "הנה", "שהיא", "אחת", "שגגת", "עבודת", "כוכבים", "וזדון", "עבודות"]
def paragraph20 : List String := ["האי", "שגגת", "עבודת", "כוכבים", "היכי", "דמי", "אי", "קסבר", "בית", "הכנסת", "הוא", "והשתחוה", "לו", "הרי", "לבו", "לשמים"]
def paragraph21 : List String := ["אלא", "דחזא", "אנדרטא", "וסגיד", "ליה", "אי", "קבליה", "עליה", "מזיד", "הוא", "אי", "לא", "קבליה", "עליה", "לא", "כלום", "הוא"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev perRite (knewIdolatry knewRites : Bool) := knewIdolatry && !knewRites

theorem textualCase (k r : Bool) :
    ((words.drop 0).take 8 = ["אחת", "שהיא", "הנה", "זדון", "עבודת", "כוכבים", "ושגגת", "עבודות"]) ∧
    (perRite k r = true ↔ (k = true ∧ r = false)) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases r <;> decide

theorem consequence (r : Bool) :
    ((words.drop 8).take 8 = ["הנה", "שהיא", "אחת", "שגגת", "עבודת", "כוכבים", "וזדון", "עבודות"]) ∧
    (perRite false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.OneThatIsManyInIdolatry
