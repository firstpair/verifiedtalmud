import VerifiedTalmud.Catalog
/-! 7:3:5. The first flag marks a mishna introduced by “in truth”, the second that it states a rule. Every such rule is a practice from Moses at Sinai. The speaker, written רבי אליעזר, is left unnamed: elsewhere the statement is Rabbi Elazar’s (ben Pedat), so the name may be a variant. The flags mark the words “in truth” and their being part of the mishna’s text: both give a rule from Sinai. -/
namespace Talmud.InTruthMeansHalakhaFromSinai
open Catalog

def words : List String := ["בֶּאֱמֶת.", "דְּאָמַר", "רִבִּי", "אֱלִיעֶזֶר.", "כָּל", "מָקוֹם", "שֶׁשָּׁנִינוּ.", "בֶּאֱמֶת.", "הֲלָכָה", "לְמֹשֶׁה", "מִסִּינַי."]

abbrev fromSinai (inTruth : Bool) : Bool := inTruth
abbrev sinaiRule (marked stated : Bool) : Bool := marked && stated

theorem textualCase (m s : Bool) :
    ((words.drop 4).take 7 = ["כָּל", "מָקוֹם", "שֶׁשָּׁנִינוּ.", "בֶּאֱמֶת.", "הֲלָכָה", "לְמֹשֶׁה", "מִסִּינַי."]) ∧
    (sinaiRule m s = true ↔ (m = true ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

theorem consequence (m s : Bool) :
    ((words.drop 0).take 4 = ["בֶּאֱמֶת.", "דְּאָמַר", "רִבִּי", "אֱלִיעֶזֶר."]) ∧
    ((fromSinai m && s) = true ↔ (m = true ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

end Talmud.InTruthMeansHalakhaFromSinai
