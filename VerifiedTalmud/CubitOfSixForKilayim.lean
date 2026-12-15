import VerifiedTalmud.Catalog
/-! 4a:1–2. The first flag marks Rava’s reading, the second the cubits of diverse kinds. On his reading the cubits of diverse kinds are measured with expansive handbreadths and those of the sukka with tight ones. Abaye emends the baraita: the cubit of diverse kinds is a cubit of six handbreadths. -/
namespace Talmud.CubitOfSixForKilayim
open Catalog

def paragraph1 : List String := ["שלא", "יהו", "מכוונות", "בשלמא", "לרבא", "כי", "היכי", "דליהויין", "הללו", "שוחקות", "והללו", "עצבות", "אלא", "לאביי", "קשיא"]
def paragraph2 : List String := ["אמר", "לך", "אביי", "אימא", "אמת", "כלאים", "באמה", "בת", "ששה"]

def words : List String := paragraph1 ++ paragraph2
abbrev measuredWide (ravaReading kilayim : Bool) : Bool := ravaReading && kilayim
abbrev kilayimCubit : Nat := 6

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 4).take 1 = ["לרבא"]) else
  if p = «abaye» then decide ((words.drop 17).take 1 = ["אביי"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 3).take 9 = ["בשלמא", "לרבא", "כי", "היכי", "דליהויין", "הללו", "שוחקות", "והללו", "עצבות"]) ∧
    (measuredWide true k = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (h : Nat) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 18).take 6 = ["אימא", "אמת", "כלאים", "באמה", "בת", "ששה"]) ∧
    (h = kilayimCubit → h = 6) := by
  refine ⟨by decide, ?_⟩
  intro e
  subst e
  rfl

end Talmud.CubitOfSixForKilayim
