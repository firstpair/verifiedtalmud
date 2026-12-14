import VerifiedTalmud.Catalog
/-! 7b:9. The flags choose Rav Ashi’s reading, mark a judge appointed for money, and mark gods of silver or gold. The literal reading leaves wood permitted, which the Gemara rejects. As a judge, called elohim, appointed for silver or gold; whatever the metal, such an appointment is forbidden. -/
namespace Talmud.GodsOfSilverAndJudgesForMoney
open Catalog

def words : List String := ["כתיב", "(שמות", "כ,", "כג)", "לא", "תעשון", "אתי", "אלהי", "כסף", "ואלהי", "זהב", "אלהי", "כסף", "ואלהי", "זהב", "הוא", "דלא", "עבדי", "הא", "דעץ", "שרי", "אמר", "רב", "אשי", "אלוה", "הבא", "בשביל", "כסף", "ואלוה", "הבא", "בשביל", "זהב"]

abbrev forbidden (ashiReading forMoney ofSilverOrGold : Bool) := if ashiReading then forMoney else ofSilverOrGold

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 21).take 4 = ["אמר", "רב", "אשי", "אלוה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 18).take 3 = ["הא", "דעץ", "שרי"]) ∧
    (forbidden false m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 24).take 8 = ["אלוה", "הבא", "בשביל", "כסף", "ואלוה", "הבא", "בשביל", "זהב"]) ∧
    (forbidden true true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.GodsOfSilverAndJudgesForMoney
