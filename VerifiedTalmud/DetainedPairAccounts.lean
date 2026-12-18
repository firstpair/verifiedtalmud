import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DetainedPairAccounts
open Catalog

/- SOURCE: Rosh Hashanah 22a:1.
MODELING: Read more than forty pairs as disjoint pairs of two witnesses. Preserve the conflict between the Mishnah's attribution to Akiva and Rabbi Yehuda's explicit denial and attribution to Zefer. Do not infer a joint action or identify Zefer with anyone else. -/

def mishnah (p : Person) (pairs : Nat) (travelers : Nat) (akivaStopped : Prop) := p=Person.akiva ∧ 40<pairs ∧ travelers=2*pairs ∧ akivaStopped

def correction (p : Person) (pairs : Nat) (travelers : Nat) (akivaStopped : Prop) (zeferStopped : Prop) := p=«rabbi-yehudah-b-ilai» ∧ 40<pairs ∧ travelers=2*pairs ∧ ¬akivaStopped ∧ zeferStopped

def attribution1 : List String := ["מעשה", "שעברו", "יותר", "מארבעים", "זוג", "ועיכבן", "ר\"ע", "כו':", "תניא", "אמר", "רבי", "יהודה", "ח\"ו", "שר\"ע", "עיכבן", "אלא", "שזפר", "ראשה", "של", "גדר", "עיכבן", "ושלח", "רבן", "גמליאל", "והורידוהו", "מגדולתו:"]

def participant (p : Person) : Bool :=
  if p = «zefer-of-geder» then decide ((attribution1.drop 16).take 4 = ["שזפר", "ראשה", "של", "גדר"]) else
  if p = «rabban-gamliel» then decide ((attribution1.drop 22).take 2 = ["רבן", "גמליאל"]) else
  false

theorem minimumIndependentOfAttribution (pairs : Nat) (travelers : Nat) (akivaStopped : Prop) (zeferStopped : Prop) : (participant «zefer-of-geder» = true ∧
     participant «rabban-gamliel» = true) ∧
    ((mishnah Person.akiva pairs travelers akivaStopped ∨ correction «rabbi-yehudah-b-ilai» pairs travelers akivaStopped zeferStopped) → 82≤travelers ∧ travelers≠83) := by
  refine ⟨by decide, ?_⟩
  unfold mishnah correction at *
  grind

theorem disagreementBeyondTheCount (pairs : Nat) (travelers : Nat) (akivaStopped : Prop) (zeferStopped : Prop) : (participant «zefer-of-geder» = true ∧
     participant «rabban-gamliel» = true) ∧
    (40<pairs → travelers=2*pairs → zeferStopped → (mishnah Person.akiva pairs travelers akivaStopped ↔ ¬correction «rabbi-yehudah-b-ilai» pairs travelers akivaStopped zeferStopped)) := by
  refine ⟨by decide, ?_⟩
  unfold mishnah correction at *
  grind

end Talmud.DetainedPairAccounts
