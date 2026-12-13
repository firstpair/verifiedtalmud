import VerifiedTalmud.Catalog
/-! 1:4:3. Rabbi Abba explains a joint rejection by the position attributed to Rabbi. Rabban Shimon ben Gamliel classifies the Samaritan with Israel instead. For the two groups in the passage, only the Samaritan’s classification changes. If the decision depends on the reported classification alone, grouping both contributors outside Israel selects Rabbi’s reading uniquely. -/
namespace Talmud.SamaritanShekelClassification
open Catalog

def words : List String := ["הַנָּכְרִי", "וְהַכּוּתִי", "שֶׁשָּׁקְלוּ", "אֵין", "מְקַבְּלִין", "מִיָּדָן.", "אָמַר", "רִבִּי", "בָּא.", "תִּיפְתָּר", "כְּמָאן", "דְּאָמַר.", "כּוּתִי", "כְגוֹי.", "דְּאִיתפַּלְּגוֹן.", "כּוּתִי", "כְגוֹי.", "דִּבְרֵי", "רִבִּי.", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר.", "כּוּתִי", "כְיִשְׂרָאֵל", "לְכָל", "דָּבָר."]

def classified (gamliel samaritan : Bool) := gamliel && samaritan

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 7).take 2 = ["רִבִּי", "בָּא."]) else
  if p = «rabi» then decide ((words.drop 17).take 2 = ["דִּבְרֵי", "רִבִּי."]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 19).take 4 = ["רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 9).take 5 = ["תִּיפְתָּר", "כְּמָאן", "דְּאָמַר.", "כּוּתִי", "כְגוֹי."] ∧
     (words.drop 19).take 9 = ["רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר.", "כּוּתִי", "כְיִשְׂרָאֵל", "לְכָל", "דָּבָר."]) ∧
    (classified false s ≠ classified true s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 0).take 6 = ["הַנָּכְרִי", "וְהַכּוּתִי", "שֶׁשָּׁקְלוּ", "אֵין", "מְקַבְּלִין", "מִיָּדָן."] ∧
     (words.drop 15).take 4 = ["כּוּתִי", "כְגוֹי.", "דִּבְרֵי", "רִבִּי."]) ∧
    ((classified g false = false ∧ classified g true = false) ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.SamaritanShekelClassification
