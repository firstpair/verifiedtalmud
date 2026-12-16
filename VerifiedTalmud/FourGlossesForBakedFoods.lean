import VerifiedTalmud.Catalog
/-! 1:3:14. Represent the Hebrew glosses as unpointed words without final punctuation. Comparing the complete lists identifies the headword uniquely within this set. The shared word for the preparation does not distinguish the market form from the one described with water. The second word does. -/
namespace Talmud.FourGlossesForBakedFoods
open Catalog

def words : List String := ["הַסּוּפְגָּנִין", "טְרִיקְטָא.", "הַדּוּבְשָׁנִין", "מֵלִי", "גָּאלָה.", "וְהָאִיסְקָרִיטִין", "חֲלִיטִין", "דְּשׁוּק.", "וְחַלַּת", "מַסְרֵת", "חֲלִיטִין", "דְּמַיֵי."]

inductive Food1032 where
  | sponge | honey | marketCake | panCake
  deriving DecidableEq
open Food1032
def gloss1032 : Food1032 → List String
  | sponge => ["טריקטא"]
  | honey => ["מלי","גאלה"]
  | marketCake => ["חליטין","דשוק"]
  | panCake => ["חליטין","דמיי"]

theorem textualCase (a b : Food1032) :
    ((words.drop 0).take 12 = ["הַסּוּפְגָּנִין", "טְרִיקְטָא.", "הַדּוּבְשָׁנִין", "מֵלִי", "גָּאלָה.", "וְהָאִיסְקָרִיטִין", "חֲלִיטִין", "דְּשׁוּק.", "וְחַלַּת", "מַסְרֵת", "חֲלִיטִין", "דְּמַיֵי."]) ∧
    (gloss1032 a = gloss1032 b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a : Food1032) :
    ((words.drop 5).take 7 = ["וְהָאִיסְקָרִיטִין", "חֲלִיטִין", "דְּשׁוּק.", "וְחַלַּת", "מַסְרֵת", "חֲלִיטִין", "דְּמַיֵי."]) ∧
    ((gloss1032 a).head? = some "חליטין" ↔ a = marketCake ∨ a = panCake) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.FourGlossesForBakedFoods
