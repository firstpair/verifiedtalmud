import VerifiedTalmud.Catalog
/-! 9:5:9. The initial response suggests human use of animal feed. Mana suggests the Sabbatical removal context. The bare name leaves the two catalog identities unresolved. Mana’s second interpretation leaves an alternative even when the first reading is removed. The general inference is therefore underdetermined. -/
namespace Talmud.ManaAndTheLimitsOfTheFeedInference
open Catalog

def words : List String := ["לֹא", "נִמְצָא", "מְאַבֵּד", "אוֹכְלֵי", "בְהֵמָה.", "תִּיפְתָּר", "בְּאוֹכְלֵי", "בְהֵמָה", "לָאָדָם.", "אָמַר", "רִבִּי", "מָנָא", "תִּיפְתָּר", "בִּקְדוּשַׁת", "שְׁבִיעִית", "בְּבִיעוּר", "וְלֵית", "שְׁמַע", "מִינָּהּ", "כְּלוּם."]

inductive Context where | humanUse | removal deriving DecidableEq
abbrev alternative := [Context.humanUse,.removal]

theorem textualCase  :
    ((words.drop 5).take 4 = ["תִּיפְתָּר", "בְּאוֹכְלֵי", "בְהֵמָה", "לָאָדָם."] ∧
     (words.drop 12).take 4 = ["תִּיפְתָּר", "בִּקְדוּשַׁת", "שְׁבִיעִית", "בְּבִיעוּר"]) ∧
    (alternative.Nodup ∧ alternative.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 3 = ["אָמַר", "רִבִּי", "מָנָא"] ∧
     (words.drop 16).take 4 = ["וְלֵית", "שְׁמַע", "מִינָּהּ", "כְּלוּם."]) ∧
    (alternative.erase .humanUse = [.removal]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ManaAndTheLimitsOfTheFeedInference
