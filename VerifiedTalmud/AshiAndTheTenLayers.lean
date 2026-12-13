import VerifiedTalmud.Catalog
/-! 69a:6–7. Compare placing the garments beside the head with keeping them beneath it while invoking stiffness. Under the modeled objection the two replies agree precisely when the second invokes stiffness. If there were a layer count at which a barrier alone always sufficed, with all larger counts also sufficient, the quoted ten-layer case forces that threshold above ten. No finite threshold is asserted. -/
namespace Talmud.AshiAndTheTenLayers
open Catalog

def paragraph6 : List String := ["וכ\"ת", "דמפסיק", "ליה", "מידי", "ביני", "ביני", "והאמר", "ר\"ש", "בן", "פזי", "אמר", "ר'", "יהושע", "בן", "לוי", "אמר", "רבי", "משום", "קהלא", "קדישא", "שבירושלים", "אפי'", "עשר", "מצעות", "זו", "על", "גב", "זו", "וכלאים", "תחתיהן", "אסור", "לישן", "עליהן", "אלא", "לאו", "שמע", "מינה", "כנגד", "ראשיהן", "שמע", "מינה"]
def paragraph7 : List String := ["רב", "אשי", "אמר", "לעולם", "תחת", "ראשיהן", "והא", "קא", "מתהני", "מכלאים", "בגדי", "כהונה", "קשין", "הן", "כי", "הא", "דאמר", "רב", "הונא", "בריה", "דר'", "יהושע", "האי", "נמטא", "גמדא", "דנרש", "שריא"]

def words : List String := paragraph6 ++ paragraph7
def barred (beneath stiff : Bool) := beneath && !stiff

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 41).take 2 = ["רב", "אשי"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 12).take 3 = ["יהושע", "בן", "לוי"]) else
  if p = «rabi» then decide ((words.drop 16).take 2 = ["רבי", "משום"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 21).take 3 = ["אפי'", "עשר", "מצעות"] ∧
     (words.drop 37).take 2 = ["כנגד", "ראשיהן"] ∧
     (words.drop 51).take 4 = ["בגדי", "כהונה", "קשין", "הן"]) ∧
    (barred false false = barred true s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (t : Nat) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 22).take 6 = ["עשר", "מצעות", "זו", "על", "גב", "זו"] ∧
     (words.drop 28).take 5 = ["וכלאים", "תחתיהן", "אסור", "לישן", "עליהן"]) ∧
    ((∀ k : Nat, k ≥ t → k ≠ 10) ↔ 10 < t) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h; have hn : ¬ 10 ≥ t := fun e => h 10 e rfl; omega
  · intro h k hk; omega

end Talmud.AshiAndTheTenLayers
