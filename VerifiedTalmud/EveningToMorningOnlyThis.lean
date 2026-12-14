import VerifiedTalmud.Catalog
/-! 11b:29–31. The first flag marks the word that would have made the whole day fit on the view under discussion. The second marks the added verse “from evening to morning”. Count the lamps and the incense. -/
namespace Talmud.EveningToMorningOnlyThis
open Catalog

def paragraph29 : List String := ["נרות", "דכתיב", "(שמות", "כט,", "לט)", "בין", "הערבים", "הכי", "נמי", "דכולי", "יומא", "כשר"]
def paragraph30 : List String := ["שאני", "התם", "דכתיב", "מערב", "ועד", "בקר", "ותניא", "(שמות", "כז,", "כא)", "מערב", "ועד", "בקר", "תן", "לה", "מדתה", "שתהא", "דולקת", "והולכת", "מערב", "ועד", "בקר", "דבר", "אחר", "אין", "לך", "עבודה", "כשרה", "מערב", "ועד", "בקר", "אלא", "זו", "בלבד"]
def paragraph31 : List String := ["קטורת", "דכתיב", "בה", "(שמות", "ל,", "ח)", "בין", "הערבים", "הכי", "נמי", "דכולי", "יומא", "כשר"]

def words : List String := paragraph29 ++ paragraph30 ++ paragraph31
abbrev fitAllDay (twilightWritten eveningToMorningWritten : Bool) := twilightWritten && !eveningToMorningWritten

theorem textualCase (e : Bool) :
    ((words.drop 36).take 10 = ["אין", "לך", "עבודה", "כשרה", "מערב", "ועד", "בקר", "אלא", "זו", "בלבד"]) ∧
    (fitAllDay true e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (l i : Nat) :
    ((words.drop 46).take 3 = ["קטורת", "דכתיב", "בה"]) ∧
    (l = 1 → i = 1 → l + i = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.EveningToMorningOnlyThis
