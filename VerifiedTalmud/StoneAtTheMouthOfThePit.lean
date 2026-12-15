import VerifiedTalmud.Catalog
/-! 53a:17–18. Rava says this reaches the dispute of Rabbi Natan and the Rabbis about two causes of one damage. The first flag is that the stone caused the stumble; the second that the pit received the fall. The stone's owner cannot say that his stone would have done no harm without the pit, for the pit's owner answers that without the stone the ox would not have fallen into the pit; so the stone's owner shares, given the pit. -/
namespace Talmud.StoneAtTheMouthOfThePit
open Catalog

def paragraph17 : List String := ["אמר", "רבא", "הניח", "אבן", "ע\"פ", "הבור", "ובא", "שור", "ונתקל", "בה", "ונפל", "בבור", "באנו", "למחלוקת", "ר'", "נתן", "ורבנן", "פשיטא"]
def paragraph18 : List String := ["מהו", "דתימא", "התם", "הוא", "דאמר", "בעל", "הבור", "לבעל", "השור", "אי", "לאו", "בירא", "דידי", "תורא", "דידך", "הוה", "קטיל", "ליה", "אבל", "הכא", "מצי", "א\"ל", "בעל", "אבן", "לבעל", "הבור", "אי", "לאו", "בירא", "דידך", "אבנא", "דידי", "מאי", "הוה", "עבדא", "אי", "הוה", "מיתקל", "בה", "הוה", "נפל", "וקאי", "קמ\"ל", "דאמר", "ליה", "אי", "לאו", "אבן", "לא", "הוה", "נפיל", "לבירא"]

def words : List String := paragraph17 ++ paragraph18
abbrev shareLiability (stone pit : Bool) : Bool := stone && pit

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 15).take 1 = ["נתן"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 12).take 2 = ["באנו", "למחלוקת"]) ∧
    (shareLiability true true = true ∧ shareLiability false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 63).take 7 = ["אי", "לאו", "אבן", "לא", "הוה", "נפיל", "לבירא"]) ∧
    (shareLiability s true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.StoneAtTheMouthOfThePit
