import VerifiedTalmud.Catalog
/-! 26a:6–7. The first flag marks benefit by sound, sight or smell alone, the second intent. Such benefit carries no liability for misuse, but is prohibited. The flags mark one who could avoid the benefit and one who intends it. The prohibition is said of those standing outside, who can avoid it, not those inside. -/
namespace Talmud.SoundSightAndSmellCarryNoMisuse
open Catalog

def paragraph6 : List String := ["איכא", "דאמרי", "אמר", "רבא", "מנא", "אמינא", "לה", "דתניא", "אמר", "ר'", "שמעון", "בן", "פזי", "אמר", "ר'", "יהושע", "בן", "לוי", "משום", "בר", "קפרא", "קול", "ומראה", "וריח", "אין", "בהן", "משום", "מעילה", "מעילה", "הוא", "דליכא", "הא", "איסורא", "איכא"]
def paragraph7 : List String := ["מאי", "לאו", "לאותן", "העומדין", "בפנים", "דלא", "אפשר", "וקא", "מיכוין", "ואסור", "לא", "לאותן", "העומדין", "בחוץ"]

def words : List String := paragraph6 ++ paragraph7
abbrev liability (senseOnly intends : Bool) : String := if !senseOnly then "misuse" else if intends then "prohibition" else "none"
abbrev prohibitedSense (canAvoid intends : Bool) := canAvoid && intends

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 3 = ["אמר", "רבא", "מנא"]) else
  if p = «rabbi-shimon-b-pazzi» then decide ((words.drop 9).take 4 = ["ר'", "שמעון", "בן", "פזי"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 14).take 4 = ["ר'", "יהושע", "בן", "לוי"]) else
  if p = «bar-kappara» then decide ((words.drop 18).take 3 = ["משום", "בר", "קפרא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-shimon-b-pazzi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 28).take 6 = ["מעילה", "הוא", "דליכא", "הא", "איסורא", "איכא"]) ∧
    (liability true true = "prohibition" ∧ liability false true = "misuse") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-shimon-b-pazzi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 44).take 4 = ["לא", "לאותן", "העומדין", "בחוץ"]) ∧
    (prohibitedSense true true = true ∧ prohibitedSense true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SoundSightAndSmellCarryNoMisuse
