import VerifiedTalmud.Catalog
/-! 52a:7–10. The first flag selects the report of the Nehardeans; the second and third say the man betrothed by intercourse and without a prior match; the last says he committed one of the other listed offenses, such as cancelling a bill of divorce. On the first report any listed offense brings flogging. The Nehardeans say Rav flogged only one who betrothed by intercourse without a prior match; the other offenses do not count. Rav Sheshet appears in the passage flogging a son-in-law and is listed as a person of the passage. -/
namespace Talmud.RavFlogsForImmodestConduct
open Catalog

def paragraph7 : List String := ["ומאן", "דמבטל", "גיטא", "ומאן", "דמסר", "מודעא", "אגיטא"]
def paragraph8 : List String := ["ומאן", "דפקיר", "שליחא", "דרבנן", "ומאן", "דשהי", "שמתא", "דרבנן", "עליה", "תלתין", "יומין", "ולא", "אתי", "לבי", "דינא", "ותבע", "לשמתיה"]
def paragraph9 : List String := ["ועל", "חתנא", "דדאיר", "בבי", "חמוהי", "דדאיר", "אין", "דחליף", "לא", "והא", "ההוא", "דחליף", "אבבא", "דבי", "חמוהי", "ונגדיה", "רב", "ששת", "ההוא", "מידם", "הוה", "דיים", "מחמתיה"]
def paragraph10 : List String := ["נהרדעי", "אמרי", "בכולהו", "לא", "מנגיד", "רב", "אלא", "למקדש", "בביאה", "ובלא", "שדוכי", "ואיכא", "דאמרי", "אפילו", "בשדוכי", "נמי", "משום", "פריצותא"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev flogged (nehardeaReport byIntercourse withoutMatch otherOffense : Bool) : Bool := if nehardeaReport then byIntercourse && withoutMatch else byIntercourse || otherOffense

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 51).take 3 = ["מנגיד", "רב", "אלא"]) else
  if p = «rav-sheshet» then decide ((words.drop 40).take 3 = ["רב", "ששת", "ההוא"]) else
  false

theorem textualCase (b w : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 0).take 3 = ["ומאן", "דמבטל", "גיטא"]) ∧
    (flogged false b w true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases w <;> decide

theorem consequence (b w : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 47).take 6 = ["נהרדעי", "אמרי", "בכולהו", "לא", "מנגיד", "רב"]) ∧
    (flogged true b w true = (b && w)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases w <;> decide

end Talmud.RavFlogsForImmodestConduct
