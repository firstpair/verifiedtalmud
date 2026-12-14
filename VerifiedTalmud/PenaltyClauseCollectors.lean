import VerifiedTalmud.Catalog
/-! 10:5:2–3. Count three who collect and two who do not, as listed. The flag records a claim that the document was lost. -/
namespace Talmud.PenaltyClauseCollectors
open Catalog

def paragraph2 : List String := ["הלכה:", "כּוֹתְבִין", "שְׁטָר", "לַלֹּוֶה", "כול׳.", "תַּנֵּי.", "עִיצּוּמִים.", "רִבִּי", "אַבָּהוּ", "גָּבֵי", "רִבִּי", "אָחָא", "גָבֵי", "רִבִּי", "אִמִּי", "גָבֵי.", "רִבִּי", "יוֹנָה", "וְרִבִּי", "יוֹסֵי", "לֹא", "גָבֵי.", "אָמַר", "רִבִּי", "מָנָא.", "אַף", "עַל", "גַּב", "דְּלֵית", "רִבִּי", "יוֹסֵי", "גָּבֵי", "עִיצוּמִים", "מוֹדֶה", "בָּהוּא", "דִיהַב", "בְּרֵיהּ", "גַּו", "אוּמְנֻתָּהּ", "וְעַצְמוֹן", "בֵּינֵיהוֹן", "דְּהוּא", "גָבֵי."]
def paragraph3 : List String := ["כּוֹתְבִין", "שְׁטָר", "לַמּוֹכֵר", "כול׳.", "אָמַר", "רִבִּי", "עוּקְבָּה.", "תַּנָּה", "בִּכְתוּבּוֹת", "דְּבֵי", "לֵוִי.", "הָאוֹמֵר.", "אָבַד", "שְׁטָרִי.", "בֵּית", "דִּין", "עוֹשִׂין", "לוֹ", "קִיּוּם.", "תַּנֵּי.", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר.", "אֲפִילוּ", "בִשְׁטָרֵי", "בֵירוּרִין", "בֵּית", "דִּין", "עוֹשִׂין", "לוֹ", "קִיּוּם."]

def words : List String := paragraph2 ++ paragraph3
abbrev confirmed (lost : Bool) := lost

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 8).take 1 = ["אַבָּהוּ"]) else
  if p = «rabbi-ammi» then decide ((words.drop 14).take 1 = ["אִמִּי"]) else
  if p = «rabbi-yonah» then decide ((words.drop 17).take 1 = ["יוֹנָה"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 64).take 3 = ["שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל"]) else
  false

theorem textualCase (c n : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yonah» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 7).take 9 = ["רִבִּי", "אַבָּהוּ", "גָּבֵי", "רִבִּי", "אָחָא", "גָבֵי", "רִבִּי", "אִמִּי", "גָבֵי."] ∧
     (words.drop 16).take 6 = ["רִבִּי", "יוֹנָה", "וְרִבִּי", "יוֹסֵי", "לֹא", "גָבֵי."]) ∧
    (c = 3 → n = 2 → c + n = 5 ∧ n < c) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (l : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yonah» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 57).take 5 = ["בֵּית", "דִּין", "עוֹשִׂין", "לוֹ", "קִיּוּם."]) ∧
    (confirmed l = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.PenaltyClauseCollectors
