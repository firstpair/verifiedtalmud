import VerifiedTalmud.Catalog
/-! 9b:17–19. The first flag marks an explicit “left”, the second the word “hand”; where only “hand” is written, the right hand is meant, so a handful taken with the left is unfit. A restriction after a restriction would amplify, but a third mention of the left hand is written there (Leviticus 14:15, 16, 26): with three mentions the left hand alone is required there. -/
namespace Talmud.UnspecifiedHandIsTheRight
open Catalog

def paragraph17 : List String := ["קמץ", "בשמאל", "[וכו']:", "מנא", "הני", "מילי", "אמר", "רבי", "זירא", "דאמר", "קרא", "(ויקרא", "ט,", "יז)", "ויקרב", "את", "המנחה", "וימלא", "כפו", "ממנה", "כף", "זה", "איני", "יודע", "מהו", "כשהוא", "אומר", "(ויקרא", "יד,", "טו)", "ולקח", "הכהן", "מלוג", "השמן", "ויצק", "על", "כף", "הכהן", "השמאלית", "כאן", "שמאלית", "הא", "כל", "מקום", "שנאמר", "כף", "אינו", "אלא", "ימין"]
def paragraph18 : List String := ["והא", "מיבעי", "ליה", "לגופיה", "שמאלית", "אחרינא", "כתיב"]
def paragraph19 : List String := ["ואימא", "אין", "מיעוט", "אחר", "מיעוט", "אלא", "לרבות", "שמאלית", "אחרינא", "כתיב", "כאן", "שמאלית", "ואין", "אחר", "שמאלית"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev rightHandMeant (specifiedLeft saysHand : Bool) := saysHand && !specifiedLeft
abbrev leftOnlyThere (mentionsOfLeft : Nat) (writtenThere : Bool) : Bool := writtenThere && decide (mentionsOfLeft ≥ 3)

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 6).take 3 = ["אמר", "רבי", "זירא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 41).take 8 = ["הא", "כל", "מקום", "שנאמר", "כף", "אינו", "אלא", "ימין"]) ∧
    (rightHandMeant false h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 65).take 6 = ["כתיב", "כאן", "שמאלית", "ואין", "אחר", "שמאלית"]) ∧
    (leftOnlyThere 3 w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.UnspecifiedHandIsTheRight
