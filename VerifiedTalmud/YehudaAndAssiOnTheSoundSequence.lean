import VerifiedTalmud.Catalog
/-! 26b:13–14. Treat a separate sound and a second breath as independent descriptions for the purpose of comparing the two replies. They differ as tests when exactly one description applies. A single breath by itself answers Assi’s question. Adding the absence of a separate sound answers Yehuda’s as well. No claim about independent physical feasibility is needed. -/
namespace Talmud.YehudaAndAssiOnTheSoundSequence
open Catalog

def paragraph13 : List String := ["גמ׳", "היכי", "תוקע", "אמר", "רב", "יהודה", "תוקע", "ומריע", "מתוך", "תקיעה", "ורב", "אסי", "אמר", "תוקע", "ומריע", "בנשימה", "אחת", "אתקין", "רב", "אסי", "בהוצל", "כשמעתיה"]
def paragraph14 : List String := ["מיתיבי", "יו\"ט", "שחל", "להיות", "בע\"ש", "תוקעין", "ולא", "מריעין", "מאי", "לאו", "לא", "מריעין", "כלל", "לא", "רב", "יהודה", "מתרץ", "לטעמיה", "ורב", "אסי", "מתרץ", "לטעמיה", "רב", "יהודה", "מתרץ", "לטעמיה", "לא", "מריעין", "בפני", "עצמה", "אלא", "מתוך", "תקיעה", "ורב", "אסי", "מתרץ", "לטעמיה", "לא", "מריעין", "בשתי", "נשימות", "אלא", "בנשימה", "אחת:"]

def words : List String := paragraph13 ++ paragraph14
def fits (p : Person) (separate twoBreaths : Bool) := if p = «rav-yehudah-b-yechezkel» then !separate else p == «rav-assi» && !twoBreaths

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 4).take 2 = ["רב", "יהודה"]) else
  if p = «rav-assi» then decide ((words.drop 18).take 2 = ["רב", "אסי"]) else
  false

theorem textualCase (s b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 48).take 4 = ["לא", "מריעין", "בפני", "עצמה"] ∧
     (words.drop 59).take 4 = ["לא", "מריעין", "בשתי", "נשימות"]) ∧
    (fits «rav-yehudah-b-yechezkel» s b ≠ fits «rav-assi» s b ↔ s ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

theorem consequence (s b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 8).take 2 = ["מתוך", "תקיעה"] ∧
     (words.drop 15).take 2 = ["בנשימה", "אחת"] ∧
     (words.drop 17).take 5 = ["אתקין", "רב", "אסי", "בהוצל", "כשמעתיה"]) ∧
    ((fits «rav-yehudah-b-yechezkel» s b = true ∧ fits «rav-assi» s b = true) ↔ s = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

end Talmud.YehudaAndAssiOnTheSoundSequence
