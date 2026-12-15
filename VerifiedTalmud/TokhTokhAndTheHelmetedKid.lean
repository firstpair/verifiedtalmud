import VerifiedTalmud.Catalog
/-! 74a:6. “Tokh, tokh”, for the sound of the legs and entrails roasting inside it. The first flag says they were put inside, the second that it is roasted. “A helmeted kid”: the entrails hang above its head on the spit. The Hebrew names him ר״ט, Rabbi Tarfon in the English; the abbreviation is not on the project’s list, so he is not listed. The first flag says the entrails hang above, the second that it is roasted. -/
namespace Talmud.TokhTokhAndTheHelmetedKid
open Catalog

def words : List String := ["ונותן", "את", "כרעיו", "וכו':", "תניא", "רבי", "ישמעאל", "קוריהו", "תוך", "תוך", "ר\"ט", "קוריהו", "גדי", "מקולס"]

abbrev tokhTokh (legsInside roasted : Bool) : Bool := legsInside && roasted
abbrev helmeted (entrailsAbove roasted : Bool) : Bool := entrailsAbove && roasted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 5).take 3 = ["רבי", "ישמעאל", "קוריהו"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 5).take 5 = ["רבי", "ישמעאל", "קוריהו", "תוך", "תוך"]) ∧
    (tokhTokh true true = true ∧ tokhTokh l false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 11).take 3 = ["קוריהו", "גדי", "מקולס"]) ∧
    (helmeted true true = true ∧ helmeted e false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TokhTokhAndTheHelmetedKid
