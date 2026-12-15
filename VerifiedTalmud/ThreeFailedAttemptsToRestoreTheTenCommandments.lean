import VerifiedTalmud.Catalog
/-! 12a:6–8. The flags mark that the community wanted to recite them and that the heretics’ grievance still applied. Restoration needs the wish without the grievance, which is why the answer is always that they were already abolished. Rabbi Natan reports one in the outlying areas, Rabba bar bar Ḥana planned one in Sura (stopped by Rav Ḥisda) and Ameimar one in Neharde’a (stopped by Rav Ashi): three in all. -/
namespace Talmud.ThreeFailedAttemptsToRestoreTheTenCommandments
open Catalog

def paragraph6 : List String := ["תניא", "נמי", "הכי", "ר'", "נתן", "אומר", "בגבולין", "בקשו", "לקרות", "כן", "אלא", "שכבר", "בטלום", "מפני", "תרעומת", "המינין"]
def paragraph7 : List String := ["רבה", "בב\"ח", "סבר", "למקבעינהו", "בסורא", "א\"ל", "רב", "חסדא", "כבר", "בטלום", "מפני", "תרעומת", "המינין"]
def paragraph8 : List String := ["אמימר", "סבר", "למקבעינהו", "בנהרדעא", "א\"ל", "רב", "אשי", "כבר", "בטלום", "מפני", "תרעומת", "המינין:"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev mayRestoreRecitation (wanted heresyGrievance : Bool) : Bool := wanted && !heresyGrievance
abbrev failedAttempts (outlying sura nehardea : Nat) : Nat := outlying + sura + nehardea

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 4).take 1 = ["נתן"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 16).take 2 = ["רבה", "בב\"ח"]) else
  if p = «rav-chisda» then decide ((words.drop 22).take 2 = ["רב", "חסדא"]) else
  if p = «amemar» then decide ((words.drop 29).take 1 = ["אמימר"]) else
  if p = «rav-ashi» then decide ((words.drop 34).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (w h : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «amemar» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 12).take 4 = ["בטלום", "מפני", "תרעומת", "המינין"]) ∧
    (mayRestoreRecitation w h = true ↔ w = true ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases h <;> decide

theorem consequence (o s n : Nat) :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «amemar» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 29).take 4 = ["אמימר", "סבר", "למקבעינהו", "בנהרדעא"]) ∧
    (o = 1 → s = 1 → n = 1 → failedAttempts o s n = 3) := by
  refine ⟨by decide, ?_⟩
  unfold failedAttempts
  omega

end Talmud.ThreeFailedAttemptsToRestoreTheTenCommandments
