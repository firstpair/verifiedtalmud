import VerifiedTalmud.Catalog
/-! 32b:7–10. The first flag marks breaking a shard, the second that the shard thereby becomes a usable vessel. The Gemara gives that as the reason for the prohibition. The first flag marks the view of Rabbi Elazar son of Rabbi Shimon, who permits, the second driving with a stick. The first tanna forbids it. -/
namespace Talmud.DrivingAnAnimalWithAStick
open Catalog

def paragraph7 : List String := ["מתני׳", "אין", "שוברין", "את", "החרס", "ואין", "חותכין", "הנייר", "לצלות", "בו", "מליח"]
def paragraph8 : List String := ["ואין", "גורפין", "תנור", "וכירים", "אבל", "מכבשין"]
def paragraph9 : List String := ["ואין", "מקיפין", "שתי", "חביות", "לשפות", "עליהן", "את", "הקדרה", "ואין", "סומכין", "את", "הקדרה", "בבקעת", "וכן", "בדלת", "ואין", "מנהיגין", "את", "הבהמה", "במקל", "ביום", "טוב", "ורבי", "אלעזר", "בר'", "שמעון", "מתיר:"]
def paragraph10 : List String := ["גמ׳", "מ\"ט", "משם", "דקא", "מתקן", "מנא"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev forbiddenBreak (breaksShard makesVessel : Bool) : Bool := breaksShard && makesVessel
abbrev drivePermitted (elazarView withStick : Bool) : Bool := elazarView || !withStick

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 40).take 3 = ["אלעזר", "בר'", "שמעון"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 1).take 4 = ["אין", "שוברין", "את", "החרס"]) ∧
    (forbiddenBreak true v = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 32).take 7 = ["ואין", "מנהיגין", "את", "הבהמה", "במקל", "ביום", "טוב"]) ∧
    (drivePermitted false true = false ∧ drivePermitted true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.DrivingAnAnimalWithAStick
