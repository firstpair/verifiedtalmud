import VerifiedTalmud.Catalog
/-! 2:2:6. A true flag marks the confession, a false flag the other items listed. The flags record being the confession and being the recitation. -/
namespace Talmud.ConfessionIsRecitation
open Catalog

def words : List String := ["תַּנִּינָן", "כָּל", "אִילֵּין", "מִילַּיָּא", "וְרִבִּי", "שִׁמְעוֹן", "פַּלִּיג.", "גַּבֵּי", "וִידּוּי", "לֵית", "רִבִּי", "שִׁמְעוֹן", "פַּלִּיג.", "וִידּוּי", "זוֹ", "קִרְיָיה.", "וְלֵית", "רִבִּי", "שִׁמְעוֹן", "פַּלִּיג", "דִּכְתִיב", "וְעָנִיתָ", "וְאָמַרְתָּ."]

abbrev shimonDisputes (confession : Bool) := !confession
abbrev sameAct (confession recitation : Bool) := confession == recitation

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 5).take 1 = ["שִׁמְעוֹן"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 7).take 6 = ["גַּבֵּי", "וִידּוּי", "לֵית", "רִבִּי", "שִׁמְעוֹן", "פַּלִּיג."]) ∧
    (shimonDisputes c = false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c r : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 13).take 3 = ["וִידּוּי", "זוֹ", "קִרְיָיה."]) ∧
    (sameAct c r = true ↔ c = r) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases r <;> decide

end Talmud.ConfessionIsRecitation
