import VerifiedTalmud.Catalog
/-! 8:3:10. Each pair records whether a warning and a penalty are expressly listed here. Inspect the start of each answer for the absence marker לית. The final answer covers both clauses. The comparison considers only presence. The absence concerns wording here. The model makes no inference about the night’s legal status. -/
namespace Talmud.ExplicitWordingForDayAndNight
open Catalog

def words : List String := ["אַזְהָרָה", "לִמְלֵאכֵת", "הַיּוֹם", "כָּל", "מְלָאכָה", "לֹא", "תַעֲשׂוּ.", "עוֹנֶשׁ", "וְהַאֲבַדְתִּי", "אֶת", "הַנֶּפֶשׁ", "הַהִיא.", "אַזְהָרָה", "לְעִינּוּי", "הַיּוֹם", "כִּי", "כָל", "הַנֶּפֶשׁ", "אֲשֶׁר", "לֹא", "תְעוּנֶּה.", "עוֹנֶשׁ", "וְנִכְרְתָה", "הַנֶּפֶשׁ", "הַהִיא.", "אַזְהָרָה", "לִמְלֶאכֶת", "הַלַּיְלָה", "לֵית", "כָּאן.", "עוֹנֶשׁ", "לֵית", "כָּאן.", "אַזְהָרָה", "וְעוֹנֶשׁ", "לְעִינּוּי", "הַלַּיְלָה", "לֵית", "כְּתִיב."]

def cited1866 (i : Nat) := words[i]? != some "לֵית"
def stated1866 (day work : Bool) :=
  let offsets := if day then (if work then (3,8) else (15,22)) else (if work then (28,31) else (37,37))
  (cited1866 offsets.1, cited1866 offsets.2)

theorem textualCase (d : Bool) :
    ((words.drop 0).take 7 = ["אַזְהָרָה", "לִמְלֵאכֵת", "הַיּוֹם", "כָּל", "מְלָאכָה", "לֹא", "תַעֲשׂוּ."] ∧
     (words.drop 12).take 9 = ["אַזְהָרָה", "לְעִינּוּי", "הַיּוֹם", "כִּי", "כָל", "הַנֶּפֶשׁ", "אֲשֶׁר", "לֹא", "תְעוּנֶּה."]) ∧
    (stated1866 d true = stated1866 d false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d e a b : Bool) :
    ((words.drop 25).take 5 = ["אַזְהָרָה", "לִמְלֶאכֶת", "הַלַּיְלָה", "לֵית", "כָּאן."] ∧
     (words.drop 33).take 6 = ["אַזְהָרָה", "וְעוֹנֶשׁ", "לְעִינּוּי", "הַלַּיְלָה", "לֵית", "כְּתִיב."]) ∧
    (stated1866 d a = stated1866 e b ↔ d = e) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases e <;> cases a <;> cases b <;> decide

end Talmud.ExplicitWordingForDayAndNight
