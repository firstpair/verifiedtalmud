import VerifiedTalmud.Catalog
/-! 9:10:5. Encode the answer as an event after a change of legal status. Using strict order of events, a single later event works for two possible dates of change exactly when it follows the later date. If the dates differ, precisely the events after the earlier change but no later than the second pass only the first test. This compares the timing premise, without deriving independent rules of divorce. -/
namespace Talmud.HaggaiAndTheChangeOfStatus
open Catalog

def words : List String := ["נִיחָא", "גֵּר.", "קָטָן.", "וְקָטָן", "מְגָרֵשׁ.", "אָמַר", "רִבִּי", "חַגַּיי.", "קִיַימְתִיהָ", "כַּיי", "דָמַר", "רִבִּי", "לָעְזָר", "בְּשֵׁם", "רִבִּי", "חֲנִינָה.", "וְהוּא", "שֶׁבָּא", "עָלֶיהָ", "מִשֶּׁנִּתְפַּקֵּחַ", "וּמִשֶּׁנִּשְׁתַּפֶּה.", "וָכָא", "הוּא", "שֶׁבָּא", "עָלֶיהָ", "מִשֶּׁהִגְדִּיל."]

def laterEvent (change event : Nat) := change < event

def inPassage (p : Person) : Bool :=
  if p = «rabbi-haggai» then decide ((words.drop 6).take 2 = ["רִבִּי", "חַגַּיי."]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 11).take 2 = ["רִבִּי", "לָעְזָר"]) else
  false

theorem textualCase (a b e : Nat) :
    (inPassage «rabbi-haggai» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 19).take 2 = ["מִשֶּׁנִּתְפַּקֵּחַ", "וּמִשֶּׁנִּשְׁתַּפֶּה."] ∧
     (words.drop 21).take 5 = ["וָכָא", "הוּא", "שֶׁבָּא", "עָלֶיהָ", "מִשֶּׁהִגְדִּיל."]) ∧
    ((laterEvent a e ∧ laterEvent b e) ↔ max a b < e) := by
  refine ⟨by decide, ?_⟩
  unfold laterEvent
  omega

theorem consequence (a b e : Nat) :
    (inPassage «rabbi-haggai» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 3).take 2 = ["וְקָטָן", "מְגָרֵשׁ."] ∧
     (words.drop 5).take 3 = ["אָמַר", "רִבִּי", "חַגַּיי."] ∧
     (words.drop 25).take 1 = ["מִשֶּׁהִגְדִּיל."]) ∧
    ((laterEvent a e ∧ ¬ laterEvent b e) ↔ a < e ∧ e ≤ b) := by
  refine ⟨by decide, ?_⟩
  unfold laterEvent
  omega

end Talmud.HaggaiAndTheChangeOfStatus
