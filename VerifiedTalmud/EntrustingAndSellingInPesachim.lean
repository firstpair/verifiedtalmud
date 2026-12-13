import VerifiedTalmud.Catalog
/-! 4:3:2. The inference corrected in Rav’s name changes an outcome exactly when sale is permitted but the proposed act is entrusting the animal. Under the distinction between sale and retained ownership, a favorable result in this comparison requires an allowed sale and an actual transfer. -/
namespace Talmud.EntrustingAndSellingInPesachim
open Catalog

def words : List String := ["הלכה:", "מוּתָּר", "לְגַדֵּל.", "אָמַר", "רִבִּי", "בָּא.", "כְּגוֹן", "מָהִיר", "שֶׁהוּא", "שִׁשָּׁה", "עָשָׂר", "מִיל", "עַל", "שִׁשָּׁה", "עָשָׂר", "מִיל.", "הֲווֹן", "בָּעֵיי", "מֵימַר.", "מָאן", "דְּאָמַר.", "מוּתָּר", "לִמְכּוֹר.", "מוּתָּר", "לְיַיחֵד.", "מָאן", "דָּמַר.", "אָסוּר", "לִמְכּוֹר", "אָסוּר", "לְיַיחֵד.", "רִבִּי", "יוֹנָה", "רִבִּי", "לָעְזָר", "בְּשֵׁם", "רַב.", "וַאֲפִילוּ", "כְּמָאן", "דְּאָמַר.", "מוּתָּר", "לִמְכּוֹר.", "אָסוּר", "לְיַיחֵד.", "מַה", "בֵין", "לִמְכּוֹר", "מַה", "בֵין", "לְיַיחֵד.", "תַּמָּן", "מִכֵּיוָן", "שֶׁהוּא", "מוֹכְרָהּ", "לוֹ", "כִּבְהֶמְתּוֹ", "שֶׁלְּגוּי", "הִיא.", "בְּרַם", "הָכָא", "בְּהֶמְתּוּ", "שֶׁלְּיִשְׂרָאֵל", "הִיא", "וְהוּא", "חָשׁוּד", "עָלֶיהָ."]

def proposed (sale _entrust : Bool) := sale
def revised (sale entrust : Bool) := sale && !entrust

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 31).take 2 = ["רִבִּי", "יוֹנָה"]) else
  if p = «rav» then decide ((words.drop 36).take 1 = ["רַב."]) else
  false

theorem textualCase (s e : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rav» = true ∧
     (words.drop 19).take 6 = ["מָאן", "דְּאָמַר.", "מוּתָּר", "לִמְכּוֹר.", "מוּתָּר", "לְיַיחֵד."] ∧
     (words.drop 37).take 7 = ["וַאֲפִילוּ", "כְּמָאן", "דְּאָמַר.", "מוּתָּר", "לִמְכּוֹר.", "אָסוּר", "לְיַיחֵד."]) ∧
    (proposed s e ≠ revised s e ↔ s = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases e <;> decide

theorem consequence (s e : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rav» = true ∧
     (words.drop 50).take 8 = ["תַּמָּן", "מִכֵּיוָן", "שֶׁהוּא", "מוֹכְרָהּ", "לוֹ", "כִּבְהֶמְתּוֹ", "שֶׁלְּגוּי", "הִיא."] ∧
     (words.drop 58).take 8 = ["בְּרַם", "הָכָא", "בְּהֶמְתּוּ", "שֶׁלְּיִשְׂרָאֵל", "הִיא", "וְהוּא", "חָשׁוּד", "עָלֶיהָ."]) ∧
    (revised s e = true ↔ s = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases e <;> decide

end Talmud.EntrustingAndSellingInPesachim
