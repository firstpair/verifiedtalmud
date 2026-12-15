import VerifiedTalmud.Catalog
/-! 6:1:23. He places it at their arrival at the mountains of Amanus. The pair records speaker and destination. The edition identifies Song of Songs 4:8. The final three tokens begin with the word read as “sing” and end with Amanah. The two place forms are distinct in the text. -/
namespace Talmud.JustusOnSongAtAmanus
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוּסְטָא", "בַּר", "שׁוּנֵם", "לִכְשֶׁיַּגִּיעוּ", "הַגָּלִיּוֹת", "לְטוּרֵי", "אֲמָנֹס", "הֵן", "עֲתִידוֹת", "לוֹמַר", "שִׁירָה.", "מַה", "טַעַם", "תָּשׁוּרִי", "מֵרֹאשׁ", "אֲמָנָה."]

abbrev reading : Person × String := («rebbi-justus-b-shunem»,"Amanus")
abbrev citedWords := ["תָּשׁוּרִי", "מֵרֹאשׁ", "אֲמָנָה."]

def inPassage (p : Person) : Bool :=
  if p = «rebbi-justus-b-shunem» then decide ((words.drop 1).take 4 = ["רִבִּי", "יוּסְטָא", "בַּר", "שׁוּנֵם"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-justus-b-shunem» = true ∧
     (words.drop 5).take 8 = ["לִכְשֶׁיַּגִּיעוּ", "הַגָּלִיּוֹת", "לְטוּרֵי", "אֲמָנֹס", "הֵן", "עֲתִידוֹת", "לוֹמַר", "שִׁירָה."]) ∧
    (reading = («rebbi-justus-b-shunem»,"Amanus")) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rebbi-justus-b-shunem» = true ∧
     (words.drop 13).take 5 = ["מַה", "טַעַם", "תָּשׁוּרִי", "מֵרֹאשׁ", "אֲמָנָה."]) ∧
    ((words.reverse.take 3).reverse = citedWords ∧ words[8]? ≠ citedWords.getLast?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JustusOnSongAtAmanus
