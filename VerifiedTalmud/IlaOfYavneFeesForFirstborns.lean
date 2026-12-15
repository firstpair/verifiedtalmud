import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 29a:1–4. The flag says the animal is large; the Sages of Yavne let Ila take four issar for a small animal and six for a large one, since the large one takes more effort. The number counts examinations of the same firstborn; the Sages allowed a wage once, so declaring it unblemished to be paid again gains nothing. -/
namespace Talmud.IlaOfYavneFeesForFirstborns
open Catalog

def paragraph1 : List String := ["כאילא", "ביבנה", "שהתירו", "לו", "ביבנה", "חכמים", "להיות", "נוטל", "ארבע", "איסרות", "לבהמה", "דקה", "וששה", "לגסה", "בין", "תם", "ובין", "בעל", "מום:"]
def paragraph2 : List String := ["גמ׳", "מ\"ט", "האי", "נפיש", "טירחיה", "והאי", "לא", "נפיש", "טירחיה:"]
def paragraph3 : List String := ["בין", "תם", "ובין", "בעל", "מום:", "בשלמא", "בעל", "מום", "משום", "דקא", "שרי", "ליה", "אלא", "תם", "אמאי", "דא\"כ", "אתי", "למיחשדיה", "ואמרי", "האי", "בעל", "מום", "תם", "הוא", "והאי", "דקא", "שרי", "ליה", "משום", "אגרא"]
def paragraph4 : List String := ["אי", "הכי", "תם", "נמי", "אמרי", "בעל", "מום", "הוא", "והאי", "דלא", "קשרי", "ליה", "סבר", "כי", "היכי", "דלשקול", "אגריה", "זימנא", "אחריתי", "חד", "זימנא", "תקינו", "ליה", "רבנן", "תרי", "זימני", "לא", "תקינו", "ליה", "רבנן:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev ilaFee (p : Person) (large : Bool) : Nat := if p = «ila-of-yavne» then (if large then 6 else 4) else 0
abbrev paidTimes (examinations : Nat) : Nat := min examinations 1

def inPassage (p : Person) : Bool :=
  if p = «ila-of-yavne» then decide ((words.drop 0).take 2 = ["כאילא", "ביבנה"]) else
  false

theorem textualCase  :
    (inPassage «ila-of-yavne» = true ∧
     (words.drop 7).take 7 = ["נוטל", "ארבע", "איסרות", "לבהמה", "דקה", "וששה", "לגסה"]) ∧
    (ilaFee «ila-of-yavne» false = 4 ∧ ilaFee «ila-of-yavne» true = 6 ∧ ilaFee «ila-of-yavne» false < ilaFee «ila-of-yavne» true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «ila-of-yavne» = true ∧
     (words.drop 77).take 10 = ["חד", "זימנא", "תקינו", "ליה", "רבנן", "תרי", "זימני", "לא", "תקינו", "ליה"]) ∧
    (n ≥ 1 → paidTimes n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold paidTimes
  omega

end Talmud.IlaOfYavneFeesForFirstborns
