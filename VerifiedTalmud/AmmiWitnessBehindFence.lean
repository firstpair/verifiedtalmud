import VerifiedTalmud.Catalog
/-! 3:8:8. In Rabbi Abbahu’s report from Rabbi Yoḥanan, applied by Rabbi Ammi, a hidden witness adds nothing to a claim. The model leaves independent proof unaffected. On the stated evidentiary screen the change from an otherwise effective open admission to a concealed one affects the claim exactly when there is an admission and no independent proof. -/
namespace Talmud.AmmiWitnessBehindFence
open Catalog

def words : List String := ["רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "הַמַּכְמִין", "עֵידָיו", "אֲחוֹרֵי", "גָּדֵר", "לֹא", "עָשָׂה", "כְלוּם.", "כְּהָדָא.", "חַד", "בַּר", "נַשׁ", "אַשְׁגַּח", "לְמֵיגוֹס", "גַּו", "אֵרִיסָטוֹן.", "אֲמַר", "לֵיהּ.", "הַב", "לִי", "מַה", "דְאַתְּ", "חַיָיב", "לִי.", "אֲמַר", "לֵיהּ.", "אִין.", "בָּתָר", "דְקָמוּן", "אֲמַר", "לֵיהּ.", "לִי", "נָא", "חַיָיב", "לָךְ", "כְּלוּם.", "אֲמַר", "לֵיהּ.", "אִית", "לִי", "סְהָדִין.", "אֲמַר", "לֵיהּ.", "לָא", "אָמְרִית", "אֶלָּא", "בְגִין", "דְלָא", "מִיעַרְבֵּב", "מְגוֹסָתָךְ.", "אֲתַא", "קוֹמֵי", "רִבִּי", "אִמִּי", "וָמַר.", "הָדָא", "דָמַר", "רִבִּי", "יוֹחָנָן.", "הַמַּכְמִין", "עֵדָיו", "אֲחוֹרֵי", "גָּדֵר", "לֹא", "עָשָׂה", "כְלוּם."]

def usable (admitted concealed : Bool) := admitted && !concealed
def established (admitted concealed independent : Bool) := independent || usable admitted concealed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 0).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-ammi» then decide ((words.drop 56).take 2 = ["רִבִּי", "אִמִּי"]) else
  false

theorem textualCase (a other : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 0).take 12 = ["רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "הַמַּכְמִין", "עֵידָיו", "אֲחוֹרֵי", "גָּדֵר", "לֹא", "עָשָׂה", "כְלוּם."] ∧
     (words.drop 54).take 5 = ["אֲתַא", "קוֹמֵי", "רִבִּי", "אִמִּי", "וָמַר."]) ∧
    (established a true other = other) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases other <;> decide

theorem consequence (a other : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 47).take 7 = ["לָא", "אָמְרִית", "אֶלָּא", "בְגִין", "דְלָא", "מִיעַרְבֵּב", "מְגוֹסָתָךְ."] ∧
     (words.drop 63).take 7 = ["הַמַּכְמִין", "עֵדָיו", "אֲחוֹרֵי", "גָּדֵר", "לֹא", "עָשָׂה", "כְלוּם."]) ∧
    (established a false other ≠ established a true other ↔ a = true ∧ other = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases other <;> decide

end Talmud.AmmiWitnessBehindFence
