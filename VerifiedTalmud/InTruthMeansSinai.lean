import VerifiedTalmud.Catalog
/-! 10:4:3. The flags mark the words “in truth” and their use in a taught text. Wherever they are taught, the rule is practice going back to Moses on Sinai. The speaker, written רבי אליעזר, is not linked: in the Jerusalem Talmud this spelling can stand for the Amora Rabbi Elazar as well as the Tanna Rabbi Eliezer. The flags mark a rule from Sinai and an argument from reasoning alone. The model assumes that a practice from Sinai is not reopened by reasoning. -/
namespace Talmud.InTruthMeansSinai
open Catalog

def words : List String := ["בֶּאֱמֶת.", "אָמַר", "רִבִּי", "אֱלִיעֶזֶר.", "כָּל", "מָקוֹם", "שֶׁשָּׁנוּ", "בֶּאֱמֶת", "הֲלָכָה", "לְמֹשֶׁה", "מִסִּינַי."]

abbrev fromSinai (inTruth taught : Bool) := inTruth && taught
abbrev openToDebate (sinaitic reasoningOnly : Bool) := !sinaitic && reasoningOnly

theorem textualCase (t : Bool) :
    ((words.drop 4).take 4 = ["כָּל", "מָקוֹם", "שֶׁשָּׁנוּ", "בֶּאֱמֶת"]) ∧
    (fromSinai true true = true ∧ fromSinai false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (r : Bool) :
    ((words.drop 8).take 2 = ["הֲלָכָה", "לְמֹשֶׁה"]) ∧
    (openToDebate true r = false ∧ openToDebate false true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.InTruthMeansSinai
