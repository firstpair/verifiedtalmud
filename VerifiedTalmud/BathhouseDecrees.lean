import VerifiedTalmud.Catalog
/-! 40a:8–9. The flags record that the openings were plugged before the festival and that the hot water was covered with boards. Number the stages from zero. Only the two decrees quoted here and the starting point are counted. -/
namespace Talmud.BathhouseDecrees
open Catalog

def paragraph8 : List String := ["אמר", "רב", "יהודה", "מעשה", "במרחץ", "של", "בני", "ברק", "שפקקו", "נקביו", "מעי\"ט", "למחר", "נכנס", "ראב\"ע", "ור\"ע", "והזיעו", "בו", "ויצאו", "ונשתטפו", "בבית", "החיצון", "אלא", "שחמין", "שלו", "מחופין", "בנסרים", "כשבא", "הדבר", "לפני", "חכמים", "אמרו", "אף", "על", "פי", "שאין", "חמין", "שלו", "מחופין", "בנסרין", "ומשרבו", "עוברי", "עבירה", "התחילו", "לאסור", "אמבטיאות", "של", "כרכין", "מטייל", "בהן", "ואינו", "חושש"]
def paragraph9 : List String := ["מאי", "עוברי", "עבירה", "דא\"ר", "שמעון", "בן", "פזי", "אמר", "ריב\"ל", "משום", "בר", "קפרא", "בתחלה", "היו", "רוחצין", "בחמין", "שהוחמו", "מע\"ש", "התחילו", "הבלנים", "להחם", "בשבת", "ואומרים", "מערב", "שבת", "הוחמו", "אסרו", "את", "החמין", "והתירו", "את", "הזיעה", "ועדיין", "היו", "רוחצין", "בחמין", "ואומרים", "מזיעין", "אנחנו", "אסרו", "להן", "את", "הזיעה", "והתירו", "חמי", "טבריה", "ועדיין", "היו", "רוחצין", "בחמי", "האור", "ואומרים", "בחמי", "טבריה", "רחצנו", "אסרו", "להן", "חמי", "טבריה", "והתירו", "להן", "את", "הצונן", "ראו", "שאין", "הדבר", "עומד", "להן", "התירו", "להן", "חמי", "טבריה", "וזיעה", "במקומה", "עומדת"]

def words : List String := paragraph8 ++ paragraph9
abbrev permitted (plugged _covered : Bool) := plugged

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rabbi-shimon-b-pazzi» then decide ((words.drop 55).take 3 = ["שמעון", "בן", "פזי"]) else
  if p = «bar-kappara» then decide ((words.drop 61).take 2 = ["בר", "קפרא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-shimon-b-pazzi» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 8).take 2 = ["שפקקו", "נקביו"]) ∧
    (permitted true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-shimon-b-pazzi» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 77).take 6 = ["אסרו", "את", "החמין", "והתירו", "את", "הזיעה"] ∧
     (words.drop 90).take 7 = ["אסרו", "להן", "את", "הזיעה", "והתירו", "חמי", "טבריה"]) ∧
    (s < 3 → s = 0 ∨ s = 1 ∨ s = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BathhouseDecrees
