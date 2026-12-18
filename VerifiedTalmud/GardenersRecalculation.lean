import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.GardenersRecalculation
open Catalog

/- SOURCE: Gittin 14a:9–11.
MODELING: Distinguish the formal undertaking in Nahman's discussion with Rava from the assumed truth of the original five-unit calculation. Model a mistaken positive excess, not simple refusal. -/

def error (p : Person) (balance : Nat) (claimed : Nat) (formal : Prop) := p=«rav-nachman-b-yaakov» ∧ formal ∧ balance<claimed

def ledger (balance : Nat) (claimed : Nat) (missing : Nat) := balance+missing=claimed

def attribution10 : List String := ["לסוף", "אזל", "עבד", "חושבנא", "בין", "דיליה", "לנפשיה", "לא", "פש", "גביה", "ולא", "מידי", "אתא", "לקמיה", "דרב", "נחמן", "א\"ל", "מאי", "איעביד", "לך", "חדא", "דאמר", "רב", "הונא", "אמר", "רב", "ועוד", "הא", "קנו", "מינך"]
def attribution11 : List String := ["א\"ל", "רבא", "אטו", "האי", "מי", "קאמר", "לא", "יהבינא", "דליכא", "גבאי", "קאמר", "א\"ל", "א\"כ", "קנין", "בטעות", "הוא", "וכל", "קנין", "בטעות", "חוזר"]

def participant (p : Person) : Bool :=
  if p = «rav-huna» then decide ((attribution10.drop 22).take 2 = ["רב", "הונא"]) else
  if p = «rav» then decide ((attribution10.drop 23).take 3 = ["הונא", "אמר", "רב"]) else
  if p = «rava» then decide ((attribution11.drop 1).take 1 = ["רבא"]) else
  false

theorem mistakeDespiteCeremony (balance : Nat) (claimed : Nat) (missing : Nat) (formal : Prop) : (participant «rav-huna» = true ∧
     participant «rav» = true ∧
     participant «rava» = true) ∧
    (ledger balance claimed missing → formal → (error «rav-nachman-b-yaakov» balance claimed formal ↔ 0<missing)) := by
  refine ⟨by decide, ?_⟩
  unfold error ledger at *
  grind

theorem entireDiscrepancy (balance : Nat) (claimed : Nat) (missing : Nat) (formal : Prop) : (participant «rav-huna» = true ∧
     participant «rav» = true ∧
     participant «rava» = true) ∧
    (ledger balance claimed missing → balance=0 → claimed=5 → formal → error «rav-nachman-b-yaakov» balance claimed formal ∧ missing=5) := by
  refine ⟨by decide, ?_⟩
  unfold error ledger at *
  grind

end Talmud.GardenersRecalculation
