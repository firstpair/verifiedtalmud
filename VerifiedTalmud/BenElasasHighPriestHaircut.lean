import VerifiedTalmud.Catalog
/-! 51a:6–7. Purpose 0 is vanity, 1 to show the haircut of the High Priest. Ben Elasa spent his money for the second, not in vain. The number counts rows of hair, the flag says the tip of each row lies beside the root of the next. Rava describes the luleyanit cut as rows set this way. The “Rabbi Yehuda” who explains the word just before is left unnamed, since א״ר יהודה here is not settled between Rav Yehuda and Rabbi Yehuda. -/
namespace Talmud.BenElasasHighPriestHaircut
open Catalog

def paragraph6 : List String := ["מאי", "בן", "אלעשה", "דתניא", "לא", "לחנם", "פיזר", "בן", "אלעשה", "את", "מעותיו", "אלא", "להראות", "בהן", "תספורת", "של", "כ\"ג"]
def paragraph7 : List String := ["דכתיב", "(יחזקאל", "מד,", "כ)", "כסום", "יכסמו", "את", "ראשיהם", "תנא", "כעין", "לולינית", "מאי", "לולינית", "א\"ר", "יהודה", "תספרתא", "יחידתא", "היכי", "דמי", "אמר", "רבא", "ראשו", "של", "זה", "בצד", "עיקרו", "של", "זה", "והיינו", "תספורת", "של", "כהן", "גדול:"]

def words : List String := paragraph6 ++ paragraph7
abbrev spent (purpose : Nat) : Bool := purpose == 1
abbrev lulianit (rows : Nat) (aligned : Bool) : Bool := aligned && rows ≥ 2

def inPassage (p : Person) : Bool :=
  if p = «ben-elasa» then decide ((words.drop 1).take 2 = ["בן", "אלעשה"]) else
  if p = «rava» then decide ((words.drop 37).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «ben-elasa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 4).take 7 = ["לא", "לחנם", "פיזר", "בן", "אלעשה", "את", "מעותיו"]) ∧
    (spent 1 = true ∧ spent 0 = false ∧ ((List.range 2).filter spent).length = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «ben-elasa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 38).take 7 = ["ראשו", "של", "זה", "בצד", "עיקרו", "של", "זה"]) ∧
    (lulianit 2 a = a ∧ lulianit 0 a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.BenElasasHighPriestHaircut
