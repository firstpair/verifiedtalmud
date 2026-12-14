import VerifiedTalmud.Catalog
/-! 69b:8–10. A calf or foal may be appraised together with its mother even though it does not yet generate revenue. This is the Mishna’s Rabban Shimon ben Gamliel, the second of the name. The first flag marks an animal that works, the second appraisal with its mother. Field rent of ten kor raised to twelve for two hundred dinars to improve the field is permitted. Kind 0 is a field, 1 a store, 2 a ship; inflation is not allowed for a store or a ship. -/
namespace Talmud.InflatingTheFieldRent
open Catalog

def paragraph8 : List String := ["רבן", "שמעון", "בן", "גמליאל", "אומר", "שמין", "עגל", "עם", "אמו", "וסיח", "עם", "אמו", "ומפריז", "על", "שדהו", "ואינו", "חושש", "משום", "רבית:"]
def paragraph9 : List String := ["גמ׳", "תנו", "רבנן", "מפריז", "על", "שדהו", "ואינו", "חושש", "משום", "רבית", "כיצד", "השוכר", "את", "השדה", "מחבירו", "בעשרה", "כורים", "חטין", "לשנה", "ואומר", "לו", "תן", "לי", "מאתים", "זוז", "ואפרנסנה", "ואני", "אעלה", "לך", "שנים", "עשר", "כורין", "לשנה", "מותר"]
def paragraph10 : List String := ["אבל", "אין", "מפריז", "לא", "על", "חנות", "ולא", "על", "ספינה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev mayAppraise (generatesRevenue withMother : Bool) : Bool := generatesRevenue || withMother
abbrev fieldRent (base : Nat) (borrowed : Bool) : Nat := if borrowed then base + 2 else base
abbrev inflatePermitted (kind : Nat) : Bool := kind == 0

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 0).take 5 = ["רבן", "שמעון", "בן", "גמליאל", "אומר"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 5).take 4 = ["שמין", "עגל", "עם", "אמו"]) ∧
    (mayAppraise g true = true ∧ mayAppraise false false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 45).take 8 = ["ואני", "אעלה", "לך", "שנים", "עשר", "כורין", "לשנה", "מותר"] ∧
     (words.drop 53).take 6 = ["אבל", "אין", "מפריז", "לא", "על", "חנות"]) ∧
    (fieldRent 10 true = 12 ∧ fieldRent 10 false = 10 ∧ inflatePermitted 0 = true ∧ inflatePermitted 1 = false ∧ inflatePermitted 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InflatingTheFieldRent
