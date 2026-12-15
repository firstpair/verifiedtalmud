import VerifiedTalmud.Catalog
/-! 4:2:3. Number the passes from one. This models the express scope of the instruction during government oppression. The passerby questions this extension. The predicate records only what the original instruction covers. -/
namespace Talmud.YannaisSinglePloughing
open Catalog

def words : List String := ["בָּרִאשׁוֹנָה", "כְּשֶׁהָיְתָה", "הַמַּלְכוּת", "אוֹנֶסֶת.", "הוֹרֵי", "רִבִּי", "יַנַּאי", "שֶׁיְּהוּ", "חוֹרְשִׁים", "חֲרִישָׁה", "רִאשׁוֹנָה.", "חַד", "מְשֻׁמָּד", "הֲוָה", "אִיעֲבַר", "חָמְתוֹן", "רַמְיָין", "קוֹבְעֳתָה.", "אֲמַר", "לוֹן", "הַאסְטוּ", "שָׁרָא", "לְכוֹן", "מִירְדִי.", "שָׁרָא", "לְכוֹן", "רַמְיָין", "קוֹבְעֳתָה."]

abbrev covered (coerced harrow : Bool) (passNumber : Nat) := coerced && !harrow && decide (passNumber = 1)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 5).take 2 = ["רִבִּי", "יַנַּאי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 0).take 4 = ["בָּרִאשׁוֹנָה", "כְּשֶׁהָיְתָה", "הַמַּלְכוּת", "אוֹנֶסֶת."] ∧
     (words.drop 7).take 4 = ["שֶׁיְּהוּ", "חוֹרְשִׁים", "חֲרִישָׁה", "רִאשׁוֹנָה."]) ∧
    (covered true false n = true ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  simp [covered]

theorem consequence (c : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 24).take 4 = ["שָׁרָא", "לְכוֹן", "רַמְיָין", "קוֹבְעֳתָה."]) ∧
    (covered c true 1 = false ∧ covered c false 1 = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.YannaisSinglePloughing
