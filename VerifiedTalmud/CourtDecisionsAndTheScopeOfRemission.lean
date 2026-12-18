import VerifiedTalmud.Catalog
/-! 10:1:18. Read the gloss with the exemption in the opening Mishnah. Group independent exceptions together. Assume an otherwise remissible claim. Allow the decision status to vary while fixing whether some other exception applies. The gloss refers to an issued judgment. -/
namespace Talmud.CourtDecisionsAndTheScopeOfRemission
open Catalog

def words : List String := ["וְכָל", "מַעֲשֵׂה", "בֵית", "דִּין", "אֵילּוּ", "גִּיזְרֵי", "דִינִין."]

abbrev survives1819 (decree otherException : Prop) := decree ∨ otherException

theorem textualCase (d e : Prop) :
    ((words.drop 0).take 7 = ["וְכָל", "מַעֲשֵׂה", "בֵית", "דִּין", "אֵילּוּ", "גִּיזְרֵי", "דִינִין."]) ∧
    ((survives1819 d e ∧ ¬ survives1819 False e) ↔ d ∧ ¬ e) := by
  refine ⟨by decide, ?_⟩
  unfold survives1819; grind

theorem consequence (e : Prop) :
    ((words.drop 0).take 7 = ["וְכָל", "מַעֲשֵׂה", "בֵית", "דִּין", "אֵילּוּ", "גִּיזְרֵי", "דִינִין."]) ∧
    ((∀ d, survives1819 d e → d) ↔ ¬ e) := by
  refine ⟨by decide, ?_⟩
  constructor
  · exact fun h he => h False (.inr he)
  · exact fun he _ h => h.resolve_right he

end Talmud.CourtDecisionsAndTheScopeOfRemission
