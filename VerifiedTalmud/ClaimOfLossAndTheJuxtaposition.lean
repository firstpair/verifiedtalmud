import VerifiedTalmud.Catalog
/-! 63b:16–17. The flags mark a false claim that the deposit was stolen and a false claim that it was lost. It excludes the claim of loss from double payment, the ruling of Rabbi Ḥiyya bar Abba; only the claim of theft pays double. The flags mark a derivation by juxtaposition and the existence of a refutation. The thief and the false claimant are juxtaposed, and a juxtaposition is not refuted; a derivation by other means falls when refuted. -/
namespace Talmud.ClaimOfLossAndTheJuxtaposition
open Catalog

def paragraph16 : List String := ["למאן", "דאמר", "חד", "בגנב", "וחד", "בטוען", "טענת", "גנב", "דהאי", "גנב", "הגנב", "אפקיה", "למעוטי", "טענת", "אבד", "דר'", "חייא", "בר", "אבא", "מנא", "ליה"]
def paragraph17 : List String := ["אמר", "לך", "הקישא", "הוא", "ואין", "משיבין", "על", "הקישא"]

def words : List String := paragraph16 ++ paragraph17
abbrev paysDouble (claimsTheft claimsLoss : Bool) : Bool := claimsTheft && !claimsLoss
abbrev derivationStands (byJuxtaposition hasRefutation : Bool) : Bool := byJuxtaposition || !hasRefutation

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 15).take 4 = ["דר'", "חייא", "בר", "אבא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 12).take 3 = ["למעוטי", "טענת", "אבד"]) ∧
    (paysDouble true false = true ∧ paysDouble t true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 23).take 6 = ["הקישא", "הוא", "ואין", "משיבין", "על", "הקישא"]) ∧
    (derivationStands true r = true ∧ derivationStands false true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ClaimOfLossAndTheJuxtaposition
