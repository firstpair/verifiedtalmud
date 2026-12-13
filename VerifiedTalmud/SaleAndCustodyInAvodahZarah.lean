import VerifiedTalmud.Catalog
import VerifiedTalmud.EntrustingAndSellingInPesachim
/-! 1:6:2. The criterion based on retaining ownership agrees with the earlier Pesachim analysis for each combination of local sale practice and custody. The formulation of the initial question differs. The same two conditions in Rav’s reply still exclude entrusting and require a permitted sale. -/
namespace Talmud.SaleAndCustodyInAvodahZarah
open Catalog

def words : List String := ["הלכה:", "מְקוֹם", "שֶׁנָּהֲגוּ", "לִמְכּוֹר", "בְּהֵמָה", "דַקָּה", "כול׳.", "מַה", "וּמוּתָּר", "לְגַדֵּל.", "אָמַר", "רִבִּי", "בָּא.", "כְּגוֹן", "מָהִיר", "שֶׁהוּא", "שִׁשָּׁה", "עָשָׂר", "מִיל", "עַל", "שִׁשָּׁה", "עָשָׂר", "מִיל.", "הֲווֹן", "בָּעֵיי", "מֵימַר.", "מָאן", "דָּמַר.", "מוּתָּר", "לִמְכּוֹר", "מוּתָּר", "לְגַדֵּל.", "וּמָאן", "דָּמַר.", "אָסוּר", "לִמְכּוֹר", "אָסוּר", "לְיַיחֵד.", "רִבִּי", "יוֹנָה", "רִבִּי", "לָעְזָר", "בְּשֵׁם", "רַב.", "וַאֲפִילוּ", "כְּמָאן", "דָּמַר.", "מוּתָּר", "לִמְכּוֹר", "אָסוּר", "לְיַיחֵד.", "מַּה", "בֵין", "לִמְכּוֹר", "מַה", "בֵין", "לְיַיחֵד.", "בְּשָׁעָה", "שֶׁמּוֹכְרָהּ", "לוֹ", "כִּבְהֶמְתּוֹ", "שֶׁלְּגוּי", "הִיא.", "בְּשָׁעָה", "שֶׁהוּא", "מְיַיחֲדָהּ", "לוֹ", "כִבְהֶמְתּוּ", "שֶׁלְּיִשְׂרָאֵל", "הִיא", "וְהוּא", "חָשׁוּד", "עָלֶיהָ."]

def retained (entrust : Bool) := entrust
def allowed (sale entrust : Bool) := sale && !retained entrust

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 38).take 2 = ["רִבִּי", "יוֹנָה"]) else
  if p = «rav» then decide ((words.drop 43).take 1 = ["רַב."]) else
  false

theorem textualCase (s e : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rav» = true ∧
     (words.drop 57).take 6 = ["בְּשָׁעָה", "שֶׁמּוֹכְרָהּ", "לוֹ", "כִּבְהֶמְתּוֹ", "שֶׁלְּגוּי", "הִיא."] ∧
     (words.drop 63).take 10 = ["בְּשָׁעָה", "שֶׁהוּא", "מְיַיחֲדָהּ", "לוֹ", "כִבְהֶמְתּוּ", "שֶׁלְּיִשְׂרָאֵל", "הִיא", "וְהוּא", "חָשׁוּד", "עָלֶיהָ."]) ∧
    (allowed s e = EntrustingAndSellingInPesachim.revised s e) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases e <;> decide

theorem consequence (s e : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rav» = true ∧
     (words.drop 38).take 6 = ["רִבִּי", "יוֹנָה", "רִבִּי", "לָעְזָר", "בְּשֵׁם", "רַב."] ∧
     (words.drop 47).take 4 = ["מוּתָּר", "לִמְכּוֹר", "אָסוּר", "לְיַיחֵד."]) ∧
    (allowed s e = true ↔ s = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  exact (EntrustingAndSellingInPesachim.consequence s e).2

end Talmud.SaleAndCustodyInAvodahZarah
