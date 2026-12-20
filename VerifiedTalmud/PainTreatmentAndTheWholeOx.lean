import VerifiedTalmud.Catalog
/-! 33a:17, 33a:18. In the Rabbis’ response to Rabbi Akiva’s derivation, compare only treatment and lost time. The narrower exclusion could leave both payable. For the mishna’s two-hundred-dinar victim use whole dinars and cap the transfer at the injuring ox. The Gemara identifies immediate assignment with Rabbi Akiva. -/
namespace Talmud.PainTreatmentAndTheWholeOx
open Catalog

def paragraph17 : List String := ["ורבנן", "אי", "מההיא", "הוה", "אמינא", "צער", "לחודיה", "אבל", "ריפוי", "ושבת", "אימא", "ליתן", "ליה", "קמ\"ל:"]
def paragraph18 : List String := ["מתני׳", "שור", "שוה", "מנה", "שנגח", "שור", "שוה", "מאתים", "ואין", "הנבילה", "יפה", "כלום", "נוטל", "את", "השור:"]
def context33ap16 : List String := ["ורבי", "עקיבא", "לפוטרו", "מארבעה", "דברים", "מנא", "ליה", "נפקא", "ליה", "(ויקרא", "כד,", "יט)", "מאיש", "כי", "יתן", "מום", "בעמיתו", "איש", "בעמיתו", "ולא", "שור", "בעמיתו"]
def context33ap15 : List String := ["ורבנן", "זה", "למה", "לי", "לפוטרו", "מארבעה", "דברים"]
def context33ap19 : List String := ["גמ׳", "מתניתין", "מני", "רבי", "עקיבא", "היא", "דתניא", "יושם", "השור", "בב\"ד", "דברי", "רבי", "ישמעאל", "רבי", "עקיבא", "אומר", "הוחלט", "השור"]
def words : List String := paragraph17 ++ paragraph18

def proposedExtras (broadExemption : Bool) (care timeLost : Nat) : Nat :=
  if broadExemption then 0 else care + timeLost
def fromOx (value carcass : Nat) := min value ((200 - carcass) / 2)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((context33ap16.drop 0).take 2 = ["ורבי", "עקיבא"]) else
  false

theorem narrowReading (care timeLost : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (context33ap15.drop 4).take 3 = ["לפוטרו", "מארבעה", "דברים"] ∧
     (words.drop 5).take 8 = ["צער", "לחודיה", "אבל", "ריפוי", "ושבת", "אימא", "ליתן", "ליה"]) ∧
    (proposedExtras false care timeLost ≠ proposedExtras true care timeLost ↔ 0 < care ∨ 0 < timeLost) := by
  refine ⟨by decide, ?_⟩
  simp [proposedExtras] <;> omega

theorem entireOx (carcass : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (context33ap19.drop 13).take 5 = ["רבי", "עקיבא", "אומר", "הוחלט", "השור"] ∧
     (words.drop 15).take 14 = ["שור", "שוה", "מנה", "שנגח", "שור", "שוה", "מאתים", "ואין", "הנבילה", "יפה", "כלום", "נוטל", "את", "השור:"]) ∧
    (fromOx 100 carcass = 100 ↔ carcass = 0) := by
  refine ⟨by decide, ?_⟩
  unfold fromOx
  omega

end Talmud.PainTreatmentAndTheWholeOx
