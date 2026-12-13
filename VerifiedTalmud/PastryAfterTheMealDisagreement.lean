import VerifiedTalmud.Catalog
/-! 6:5:3. Rabbi Ammi reports Rabbi Yoḥanan’s disagreement. The broader reading also reported in Rabbi Zeira’s name includes the case where none of the same kind was eaten during the meal. Only the absence of the same food during the meal separates the two proposed scopes. This does not decide which blessing is at issue. -/
namespace Talmud.PastryAfterTheMealDisagreement
open Catalog

def words : List String := ["רִבִּי", "חֶלְבּוֹ", "רַב", "הוּנָא", "רַב", "בְּשֵׁם", "רִבִּי", "חִיָיא", "רוּבָּא", "פַּת", "הַבָּאָה", "כִּיסְנִין", "אַחַר", "הַמָּזוֹן", "טְעוּנָה", "בְרָכָה", "לְפָנֶיהָ", "וּלְאַחֲרֶיהָ.", "אָמַר", "רִבִּי", "אַמִּי", "רִבִּי", "יוֹחָנָן", "פְּלִיג.", "אָמַר", "רִבִּי", "מָנָא", "לְרִבִּי", "חִזְקִיָּה", "בְּמַה", "הוּא", "פְלִיג.", "כְּשֶׁאָכַל", "מֵאוֹתוֹ", "הַמָּזוֹן", "בְּאֶמְצַע", "הַמָּזוֹן.", "אָמַר", "לֵיהּ", "אֲפִילוּ", "לֹא", "אָכַל", "מֵאוֹתוֹ", "הַמִּין", "בְּאֶמְצַע", "הַמָּזוֹן.", "אָתָא", "רַב", "חַגַּי", "בְּשֵׁם", "רִבִּי", "זְעִירָא", "אֲפִילוּ", "לֹא", "אָכַל", "מֵאוֹתוֹ", "הַמִּין", "בְּאֶמְצַע", "הַמָּזוֹן."]

def disputed (extended ateDuring : Bool) := extended || ateDuring

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 19).take 2 = ["רִבִּי", "אַמִּי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 21).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rav-zera» then decide ((words.drop 50).take 2 = ["רִבִּי", "זְעִירָא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 19).take 5 = ["רִבִּי", "אַמִּי", "רִבִּי", "יוֹחָנָן", "פְּלִיג."] ∧
     (words.drop 39).take 7 = ["אֲפִילוּ", "לֹא", "אָכַל", "מֵאוֹתוֹ", "הַמִּין", "בְּאֶמְצַע", "הַמָּזוֹן."]) ∧
    (disputed true a = true ∧ disputed false a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 32).take 5 = ["כְּשֶׁאָכַל", "מֵאוֹתוֹ", "הַמָּזוֹן", "בְּאֶמְצַע", "הַמָּזוֹן."] ∧
     (words.drop 39).take 7 = ["אֲפִילוּ", "לֹא", "אָכַל", "מֵאוֹתוֹ", "הַמִּין", "בְּאֶמְצַע", "הַמָּזוֹן."]) ∧
    (disputed true a ≠ disputed false a ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.PastryAfterTheMealDisagreement
