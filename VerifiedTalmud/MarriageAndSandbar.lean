import VerifiedTalmud.Catalog

namespace Talmud.MarriageAndSandbar
open Catalog

/- SOURCE: Shabbat 56b:13–14.
MODELING: Track the sequence narrated by Shmuel at Solomon's marriage. Place the reed at the initial event and distinguish the later stages strictly, without claiming historical dates or requiring the bracketed identification of Rome. -/

def order (p : Person) (marriage : Nat) (reed : Nat) (sand : Nat) (city : Nat) := p=«shmuel-(amora)» ∧ reed=marriage ∧ reed<sand ∧ sand<city

theorem intervalBound (marriage : Nat) (reed : Nat) (sand : Nat) (city : Nat) : order «shmuel-(amora)» marriage reed sand city → marriage+2≤city := by
  unfold order at *
  grind

theorem minimumDurationFixesTheMiddle (marriage : Nat) (reed : Nat) (sand : Nat) (city : Nat) : order «shmuel-(amora)» marriage reed sand city → city=marriage+2 → sand=marriage+1 ∧ city=sand+1 := by
  unfold order at *
  grind

end Talmud.MarriageAndSandbar
