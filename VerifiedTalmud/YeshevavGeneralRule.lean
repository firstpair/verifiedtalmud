import VerifiedTalmud.Catalog
/-! 32a:18–19. A true flag means the slaughter itself was invalid. A false flag means a separate cause disqualified a properly slaughtered animal. The Gemara goes on to test the rule against the list of tereifot. The model covers only the two classes of the rule. -/
namespace Talmud.YeshevavGeneralRule
open Catalog

def paragraph18 : List String := ["כלל", "אמר", "רבי", "ישבב", "משום", "רבי", "יהושע", "כל", "שנפסלה", "בשחיטתה", "נבלה", "כל", "ששחיטתה", "כראוי", "ודבר", "אחר", "גרם", "לה", "ליפסל", "טרפה", "והודה", "לו", "רבי", "עקיבא:"]
def paragraph19 : List String := ["גמ׳", "שחט", "את", "הוושט", "וכו'", "והודה", "לו", "רבי", "עקיבא", "ורמינהי", "אלו", "טרפות", "בבהמה"]

def words : List String := paragraph18 ++ paragraph19
abbrev carcass (slaughterFailed : Bool) := slaughterFailed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yeshevav» then decide ((words.drop 3).take 1 = ["ישבב"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 6).take 1 = ["יהושע"]) else
  if p = «rabbi-akiva» then decide ((words.drop 32).take 1 = ["עקיבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yeshevav» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 7).take 13 = ["כל", "שנפסלה", "בשחיטתה", "נבלה", "כל", "ששחיטתה", "כראוי", "ודבר", "אחר", "גרם", "לה", "ליפסל", "טרפה"]) ∧
    (carcass s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yeshevav» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 29).take 8 = ["והודה", "לו", "רבי", "עקיבא", "ורמינהי", "אלו", "טרפות", "בבהמה"]) ∧
    (carcass a ≠ carcass b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.YeshevavGeneralRule
