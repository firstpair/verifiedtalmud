import VerifiedTalmud.Catalog
/-! 80b:4. Count his years and mark that he grew two hairs. One who is twenty without two hairs is such a eunuch. The flags mark his view, urine that raises no foam, and a beardless man. On his view the sign is urine that does not foam; the first Tanna gives a lack of beard among other signs. Rabban Shimon ben Gamliel is taken to be the second, of Usha; Rabbi Yehuda ben Yair has no catalog entry. -/
namespace Talmud.EunuchByNatureAtTwenty
open Catalog

def words : List String := ["ת\"ר", "איזהו", "סריס", "חמה", "כל", "שהוא", "בן", "עשרים", "ולא", "הביא", "שתי", "שערות", "ואפילו", "הביא", "לאחר", "מכאן", "הרי", "הוא", "כסריס", "לכל", "דבריו", "ואלו", "הן", "סימניו", "כל", "שאין", "לו", "זקן", "ושערו", "לקוי", "ובשרו", "מחליק", "רשב\"ג", "אומר", "משום", "רבי", "יהודה", "בן", "יאיר", "כל", "שאין", "מימיו", "מעלין", "רתיחות"]

abbrev sarisChama (age : Nat) (twoHairs : Bool) : Bool := decide (age ≥ 20) && !twoHairs
abbrev sign (rsbgView noFoam beardless : Bool) := if rsbgView then noFoam else beardless

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 32).take 2 = ["רשב\"ג", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 4).take 8 = ["כל", "שהוא", "בן", "עשרים", "ולא", "הביא", "שתי", "שערות"]) ∧
    (sarisChama 20 false = true ∧ sarisChama 19 false = false ∧ sarisChama 20 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b n : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 39).take 5 = ["כל", "שאין", "מימיו", "מעלין", "רתיחות"]) ∧
    (sign true true b = true ∧ sign true false b = false ∧ sign false n true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases n <;> decide

end Talmud.EunuchByNatureAtTwenty
