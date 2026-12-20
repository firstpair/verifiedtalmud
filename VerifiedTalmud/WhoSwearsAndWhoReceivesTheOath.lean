import VerifiedTalmud.Catalog
/-! 38b:19, 38b:27. Separate having a claim that by itself triggers an oath, receiving the benefit of an oath otherwise required, and taking the oath oneself. An independent ground is an explicit parameter. Relate the procedure reported by Rav Yehuda from Rav to the warning about the Sinai command. In a record with strictly increasing event positions, awareness supplied by the warning precedes completion of the oath. -/
namespace Talmud.WhoSwearsAndWhoReceivesTheOath
open Catalog

def paragraph19 : List String := ["אין", "נשבעין", "על", "טענת", "חרש", "שוטה", "וקטן", "ואין", "משביעין", "את", "הקטן", "אבל", "נשבעין", "לקטן", "ולהקדש:"]
def paragraph27 : List String := ["אומרים", "לו", "הוי", "יודע"]
def context38bp20 : List String := ["גמ׳", "היכי", "משבעינן", "ליה", "אמר", "רב", "יהודה", "אמר", "רב", "משביעין", "אותו", "בשבועה", "האמורה", "בתורה", "דכתיב", "(בראשית", "כד,", "ג)", "ואשביעך", "בה'", "אלהי", "השמים"]
def context38bp26 : List String := ["ת\"ר", "שבועת", "הדיינין", "אף", "היא", "בלשונה", "נאמרה"]
def context39ap1 : List String := ["שכל", "העולם", "כולו", "נזדעזע", "בשעה", "שאמר", "הקב\"ה", "בסיני", "(שמות", "כ,", "ו)", "לא", "תשא", "את", "שם", "ה'", "אלהיך", "לשוא"]
def words : List String := paragraph19 ++ paragraph27

def available (minorSwears minorClaims independentGround : Bool) :=
  !minorSwears && (!minorClaims || independentGround)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context38bp20.drop 4).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((context38bp20.drop 7).take 2 = ["אמר", "רב"]) else
  false

theorem roles (c g : Bool) :
    ((words.drop 7).take 8 = ["ואין", "משביעין", "את", "הקטן", "אבל", "נשבעין", "לקטן", "ולהקדש:"]) ∧
    (available true c g = false ∧ (available false true g = true ↔ g = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases g <;> decide

theorem beforeSwearing (start warned completed : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (context38bp26.drop 1).take 6 = ["שבועת", "הדיינין", "אף", "היא", "בלשונה", "נאמרה"] ∧
     (context39ap1.drop 0).take 4 = ["שכל", "העולם", "כולו", "נזדעזע"] ∧
     (context39ap1.drop 11).take 7 = ["לא", "תשא", "את", "שם", "ה'", "אלהיך", "לשוא"] ∧
     (words.drop 15).take 4 = ["אומרים", "לו", "הוי", "יודע"]) ∧
    (start < warned → warned < completed → 2 ≤ completed - start ∧ warned ≠ completed) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.WhoSwearsAndWhoReceivesTheOath
