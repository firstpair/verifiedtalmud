import VerifiedTalmud.Catalog
/-! 61b:20–21. The first flag marks bowing to an idol, the second bowing to a person worshipped as Haman was. One may bow to a person like oneself, but not to one worshipped as Haman. The first flag marks worship from love, the second from fear. Rava reads the baraita: like Haman in being an object of idolatry, but unlike Haman, who was worshipped from fear; so he holds one who worships from fear is exempt, against Abaye. -/
namespace Talmud.BowingToOneWorshippedLikeHaman
open Catalog

def paragraph20 : List String := ["אמר", "אביי", "מנא", "אמינא", "לה", "דתניא", "(שמות", "כ,", "ד)", "לא", "תשתחוה", "להם", "להם", "אי", "אתה", "משתחוה", "אבל", "אתה", "משתחוה", "לאדם", "כמותך", "יכול", "אפילו", "נעבד", "כהמן", "ת\"ל", "(שמות", "כ,", "ד)", "ולא", "תעבדם", "והא", "המן", "מיראה", "הוה", "נעבד"]
def paragraph21 : List String := ["ורבא", "כהמן", "ולא", "כהמן", "כהמן", "דאיהו", "גופיה", "עבודת", "כוכבים", "ולא", "כהמן", "דאילו", "המן", "מיראה", "והכא", "לאו", "מיראה"]

def words : List String := paragraph20 ++ paragraph21
abbrev forbiddenBow (toIdol likeHaman : Bool) := toIdol || likeHaman
abbrev ravaLiable (fromLove fromFear : Bool) := fromLove && !fromFear

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((words.drop 36).take 1 = ["ורבא"]) else
  if p = «haman» then decide ((words.drop 24).take 1 = ["כהמן"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «haman» = true ∧
     (words.drop 16).take 5 = ["אבל", "אתה", "משתחוה", "לאדם", "כמותך"]) ∧
    (forbiddenBow false false = false ∧ forbiddenBow false true = true ∧ forbiddenBow true h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (l : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «haman» = true ∧
     (words.drop 45).take 5 = ["ולא", "כהמן", "דאילו", "המן", "מיראה"]) ∧
    (ravaLiable true false = true ∧ ravaLiable l true = false ∧ ravaLiable false false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.BowingToOneWorshippedLikeHaman
