import VerifiedTalmud.Catalog
/-! 3:4:8. Count distinct speakers from two disjoint groups. The teaching restricts the response to one speaker overall. The teaching invokes the singular wording in Deuteronomy. Assume the original response already had a speaker and count only additional distinct speakers. -/
namespace Talmud.OneVoiceInTheFirstFruitsResponse
open Catalog

def words : List String := ["תַּנֵּי.", "אֵין", "עֲנִיָיה", "אֶלָּא", "מִפִּי", "אֶחָד.", "וְלֹא", "עוֹד", "אֶלָּא", "שֶׁסָּמְכוּ", "לְמִקְרָא", "וְעָנִיתָ", "וְאָמַרְתָּ."]

abbrev voice2107 (a b : Nat) := a+b = 1

theorem textualCase (a b : Nat) :
    ((words.drop 1).take 5 = ["אֵין", "עֲנִיָיה", "אֶלָּא", "מִפִּי", "אֶחָד."]) ∧
    (voice2107 a b ↔ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1)) := by
  refine ⟨by decide, ?_⟩
  unfold voice2107
  omega

theorem consequence (a b n : Nat) :
    ((words.drop 1).take 12 = ["אֵין", "עֲנִיָיה", "אֶלָּא", "מִפִּי", "אֶחָד.", "וְלֹא", "עוֹד", "אֶלָּא", "שֶׁסָּמְכוּ", "לְמִקְרָא", "וְעָנִיתָ", "וְאָמַרְתָּ."]) ∧
    (voice2107 a b → (voice2107 a (b+n) ↔ n = 0)) := by
  refine ⟨by decide, ?_⟩
  unfold voice2107
  omega

end Talmud.OneVoiceInTheFirstFruitsResponse
