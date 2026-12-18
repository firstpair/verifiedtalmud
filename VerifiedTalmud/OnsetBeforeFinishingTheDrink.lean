import VerifiedTalmud.Catalog
/-! 3:4:2. Use the comparison in the answer. The onset, completion and end of the observation interval are three times. Completion is measured at the end of that interval. Quantify over possible completion times in discrete units. The illustration leaves the actual time open. -/
namespace Talmud.OnsetBeforeFinishingTheDrink
open Catalog

def words : List String := ["הלכה:", "אֵינָהּ", "מַסְפֶּקֶת", "לִשְׁתּוֹת", "כוּל'.", "וְלֹא", "כֵן", "סְבַרִנַן", "מֵימָר.", "כֻּולּהֹן", "וְלֹא", "מִקְצָתָן.", "כְּאִינִשׁ", "דְּאָמַר.", "לָא", "אַסְפֵּיק", "פְּלָן", "לְמִישְׁתֵּי", "עַד", "דְּאִיתְחַלְחֵל."]

abbrev early1822 (onset finish : Nat) := onset < finish
abbrev complete1822 (finish stop : Nat) := finish ≤ stop

theorem textualCase (a f t : Nat) :
    ((words.drop 9).take 3 = ["כֻּולּהֹן", "וְלֹא", "מִקְצָתָן."] ∧
     (words.drop 14).take 6 = ["לָא", "אַסְפֵּיק", "פְּלָן", "לְמִישְׁתֵּי", "עַד", "דְּאִיתְחַלְחֵל."]) ∧
    (early1822 a f ∧ complete1822 f t ↔ a + 1 ≤ f ∧ f ≤ t) := by
  refine ⟨by decide, ?_⟩
  unfold early1822 complete1822
  omega

theorem consequence (a t : Nat) :
    ((words.drop 14).take 6 = ["לָא", "אַסְפֵּיק", "פְּלָן", "לְמִישְׁתֵּי", "עַד", "דְּאִיתְחַלְחֵל."]) ∧
    ((∃ f, early1822 a f ∧ complete1822 f t) ↔ a < t) := by
  refine ⟨by decide, ?_⟩
  unfold early1822 complete1822
  constructor
  · rintro ⟨f,h,k⟩; omega
  · intro h; exact ⟨t,h,Nat.le_refl t⟩

end Talmud.OnsetBeforeFinishingTheDrink
