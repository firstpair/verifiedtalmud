import VerifiedTalmud.Catalog
/-! 27a:7–8. The mishna lists three exceptions (what is fit for lying, what is fit for sitting, and a person), yet the riding seat is a fourth. The statement is attributed to Abaye or, some say, to Rabbi Yirmeya; both are listed as the alternative speakers. A general statement binds only when it is exhaustive; since the riding seat is omitted, one may not learn from general statements, even where “except” is said. The flags mark a stated rule and an exhaustive list. -/
namespace Talmud.RidingSeatBeyondTheRule
open Catalog

def paragraph7 : List String := ["אמר", "אביי", "ואיתימא", "רבי", "ירמיה", "אף", "אנן", "נמי", "תנינא", "עוד", "כלל", "אחר", "אמרו", "כל", "שנישא", "על", "גבי", "הזב", "טמא", "וכל", "שהזב", "נישא", "עליו", "טהור", "חוץ", "מן", "הראוי", "למשכב", "ומושב", "והאדם", "ותו", "ליכא", "והא", "איכא", "מרכב"]
def paragraph8 : List String := ["האי", "מרכב", "היכי", "דמי", "אי", "דיתיב", "עליה", "היינו", "מושב", "אנן", "הכי", "קאמרינן", "הא", "איכא", "גבא", "דאוכפא", "דתניא", "האוכף", "טמא", "מושב", "והתפוס", "טמא", "מרכב", "אלא", "שמע", "מינה", "אין", "למידין", "מן", "הכללות", "ואפילו", "במקום", "שנאמר", "בו", "חוץ"]

def words : List String := paragraph7 ++ paragraph8
abbrev exceptions (listed unlisted : Nat) : Nat := listed + unlisted
abbrev ruleBinds (stated exhaustive : Bool) := stated && exhaustive

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["אמר", "אביי", "ואיתימא"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 2).take 3 = ["ואיתימא", "רבי", "ירמיה"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 24).take 6 = ["חוץ", "מן", "הראוי", "למשכב", "ומושב", "והאדם"]) ∧
    (exceptions 3 1 = 4 ∧ exceptions a b = b + a) := by
  refine ⟨by decide, ?_⟩
  unfold exceptions
  omega

theorem consequence (s e : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 61).take 4 = ["אין", "למידין", "מן", "הכללות"]) ∧
    (ruleBinds s false = false ∧ ruleBinds true e = e) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases e <;> decide

end Talmud.RidingSeatBeyondTheRule
