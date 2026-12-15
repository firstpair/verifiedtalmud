import VerifiedTalmud.Catalog
/-! 24b:8–9. The flags mark that the priest’s hands are blemished and that they are dyed with satis. Rabbi Yehuda adds dyed hands to blemished ones, since people stare at them; only hands free of both may bless. The flags mark that the hands are spotted with white blotches and that they are crooked, as the baraita adds. Either disqualifies the priest. -/
namespace Talmud.DyedHandsAndSpottedHands
open Catalog

def paragraph8 : List String := ["מתני׳", "כהן", "שיש", "בידיו", "מומין", "לא", "ישא", "את", "כפיו", "ר'", "יהודה", "אומר", "אף", "מי", "שהיו", "ידיו", "צבועות", "סטיס", "לא", "ישא", "את", "כפיו", "מפני", "שהעם", "מסתכלין", "בו:"]
def paragraph9 : List String := ["גמ׳", "תנא", "מומין", "שאמרו", "בפניו", "ידיו", "ורגליו", "אמר", "ר'", "יהושע", "בן", "לוי", "ידיו", "בוהקניות", "לא", "ישא", "את", "כפיו", "תניא", "נמי", "הכי", "ידיו", "בוהקניות", "לא", "ישא", "את", "כפיו", "עקומות", "עקושות", "לא", "ישא", "את", "כפיו"]

def words : List String := paragraph8 ++ paragraph9
abbrev mayLiftHands (blemished dyed : Bool) : Bool := !blemished && !dyed
abbrev mayBlessWithHands (spotted crooked : Bool) : Bool := !spotted && !crooked

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 10).take 1 = ["יהודה"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 35).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase (b d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 12).take 10 = ["אף", "מי", "שהיו", "ידיו", "צבועות", "סטיס", "לא", "ישא", "את", "כפיו"]) ∧
    (mayLiftHands b d = true ↔ b = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases d <;> decide

theorem consequence (s c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 38).take 6 = ["ידיו", "בוהקניות", "לא", "ישא", "את", "כפיו"]) ∧
    (mayBlessWithHands s c = true ↔ s = false ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

end Talmud.DyedHandsAndSpottedHands
