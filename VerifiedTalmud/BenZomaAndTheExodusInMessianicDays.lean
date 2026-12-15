import VerifiedTalmud.Catalog
/-! 12b:26–27. The flag marks the days of the Messiah. Ben Zoma (Shimon ben Zoma) cites Jeremiah: they will no longer say “who brought Israel up out of Egypt”, so in those days the exodus is not mentioned. Rank 1 is primary and rank 2 secondary. The Sages answer that the exodus is not uprooted: redemption from the kingdoms becomes primary and the exodus secondary to it. -/
namespace Talmud.BenZomaAndTheExodusInMessianicDays
open Catalog

def paragraph26 : List String := ["גמ׳", "תניא", "אמר", "להם", "בן", "זומא", "לחכמים", "וכי", "מזכירין", "יציאת", "מצרים", "לימות", "המשיח", "והלא", "כבר", "נאמר", "(ירמיהו", "כג,", "ז)", "הנה", "ימים", "באים", "נאם", "ה'", "ולא", "יאמרו", "עוד", "חי", "ה'", "אשר", "העלה", "את", "בני", "ישראל", "מארץ", "מצרים", "כי", "אם", "חי", "ה'", "אשר", "העלה", "ואשר", "הביא", "את", "זרע", "בית", "ישראל", "מארץ", "צפונה", "ומכל", "הארצות", "אשר", "הדחתים", "שם"]
def paragraph27 : List String := ["אמרו", "לו", "לא", "שתעקר", "יציאת", "מצרים", "ממקומה", "אלא", "שתהא", "שעבוד", "מלכיות", "עיקר", "ויציאת", "מצרים", "טפל", "לו"]

def words : List String := paragraph26 ++ paragraph27
abbrev exodusMentioned (p : Person) (messianic : Bool) : Bool := !(decide (p = «shimon-b-zoma») && messianic)
abbrev rank (kingdoms : Bool) : Nat := if kingdoms then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-zoma» then decide ((words.drop 4).take 2 = ["בן", "זומא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «shimon-b-zoma» = true ∧
     (words.drop 2).take 11 = ["אמר", "להם", "בן", "זומא", "לחכמים", "וכי", "מזכירין", "יציאת", "מצרים", "לימות", "המשיח"]) ∧
    (exodusMentioned «shimon-b-zoma» m = false ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «shimon-b-zoma» = true ∧
     (words.drop 62).take 9 = ["אלא", "שתהא", "שעבוד", "מלכיות", "עיקר", "ויציאת", "מצרים", "טפל", "לו"]) ∧
    (rank true = 1 ∧ rank false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BenZomaAndTheExodusInMessianicDays
