import VerifiedTalmud.Catalog
/-! 9:1:11. The first flag says the woman is his own daughter, the second that he leads her into harlotry. Leviticus 19:29 forbids desecrating one’s daughter by harlotry, which also warns against relations with her. The number counts the verses that supply the warning. Rebbi Yose ben Rebbi Abun says one may also learn it from there, a second source besides the one already given. -/
namespace Talmud.DaughterDesecratedThroughHarlotry
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "עוֹד", "הוּא", "אִית", "לֵיהּ", "אַזְהָרָה", "מִן", "תַּמָּן.", "אַל", "תְּחַלֵּל", "אֶת", "בִּתְּךָ", "לְהַזְנוֹתָהּ."]

abbrev warned (ownDaughter forcedToHarlotry : Bool) : Bool := ownDaughter && forcedToHarlotry
abbrev sources (fromThere : Bool) : Nat := if fromThere then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 0).take 5 = ["אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  false

theorem textualCase (d h : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 12).take 4 = ["אַל", "תְּחַלֵּל", "אֶת", "בִּתְּךָ"]) ∧
    (warned d h = true ↔ d = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases h <;> decide

theorem consequence  :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 5).take 6 = ["עוֹד", "הוּא", "אִית", "לֵיהּ", "אַזְהָרָה", "מִן"]) ∧
    (sources true = 2 ∧ sources false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DaughterDesecratedThroughHarlotry
