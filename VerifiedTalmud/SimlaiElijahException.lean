import VerifiedTalmud.Catalog
/-! 1:11:8. Given Rabbi Yose ben Ḥanina’s necessary condition, the report of Elijah offering during the ban is consistent with it exactly if the authorization condition holds. Rabbi Simlai’s appeal to a command changes the consistency test exactly for an offering during a ban. This is a test of the reported condition alone. -/
namespace Talmud.SimlaiElijahException
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה.", "אֵין", "הַבָּמָה", "נִיתֶּרֶת", "אֶלָּא", "בְּנָבִיא.", "מַה", "טַעַם.", "הִשָּׁמֶר", "לְךָ", "פֶּן", "תַּעֲלֶה", "עוֹלוֹתֶיךָ", "בְּכָל", "מָקוֹם", "אֲשֶׁר", "תִּרְאֶה.", "כִּי", "אִם", "בַּמָּקוֹם", "וגו׳.", "וְאֵלִיָּהוּ", "מַקְרִיב", "בִּשְׁעַת", "אִיסּוּר", "הָבָּמוֹת.", "אָמַר", "רִבִּי", "שִׂמְלַאי.", "דִּבִּירָא", "אָמַר", "לֵיהּ.", "וּבִדְבָרְךָ", "עָשִׂיתִי.", "וּבִדִיבּוּרְךָ", "עָשִׂיתִי."]

def consistent (restricted offering authorized : Bool) := !(restricted && offering) || authorized

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 1).take 4 = ["רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה."]) else
  if p = «rabbi-simlai» then decide ((words.drop 31).take 2 = ["רִבִּי", "שִׂמְלַאי."]) else
  if p = «elijah» then decide ((words.drop 25).take 1 = ["וְאֵלִיָּהוּ"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-simlai» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 5).take 5 = ["אֵין", "הַבָּמָה", "נִיתֶּרֶת", "אֶלָּא", "בְּנָבִיא."] ∧
     (words.drop 25).take 5 = ["וְאֵלִיָּהוּ", "מַקְרִיב", "בִּשְׁעַת", "אִיסּוּר", "הָבָּמוֹת."]) ∧
    (consistent true true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (r o : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-simlai» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 30).take 10 = ["אָמַר", "רִבִּי", "שִׂמְלַאי.", "דִּבִּירָא", "אָמַר", "לֵיהּ.", "וּבִדְבָרְךָ", "עָשִׂיתִי.", "וּבִדִיבּוּרְךָ", "עָשִׂיתִי."]) ∧
    (consistent r o true ≠ consistent r o false ↔ r = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases o <;> decide

end Talmud.SimlaiElijahException
