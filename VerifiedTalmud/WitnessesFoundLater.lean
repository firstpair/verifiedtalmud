import VerifiedTalmud.Catalog
/-! 3:12:1. The first flag marks Rabban Simeon ben Gamliel’s view, the second that he did not know of them when he said he had none. The first tanna rejects them. The flags are as before. He accepts witnesses or proof found later if he did not know of them. The Rabban Simeon ben Gamliel of this Mishnah is taken to be the second of that name. -/
namespace Talmud.WitnessesFoundLater
open Catalog

def words : List String := ["משנה:", "אָמְרוּ", "לוֹ", "הָבֵא", "עֵדִים", "אָמַר", "אֵין", "לִי", "עֵדִים", "הָבֵא", "רְאָיָה", "אָמַר", "אֵין", "לִי", "רְאָיָה", "וּלְאַחַר", "זְמַן", "מָצָא", "רְאָיָה", "וּמָצָא", "עֵדִים", "הֲרֵי", "זֶה", "אֵינוֹ", "כְלוּם.", "אָמַר", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "מַה", "יַּעֲשֶׂה", "לֹא", "הָיָה", "יוֹדֵעַ", "שֶׁיֵּשׁ", "לוֹ", "עֵדִים", "וּמָצָא", "עֵדִים", "וְלֹא", "הָיָה", "יוֹדֵעַ", "שֶׁיֵּשׁ", "לֹו", "רְאָיָה", "וּמָצָא", "רְאָיָה.", "אָמְרוּ", "לוֹ", "הָבֵא", "עֵדִים", "אָמַר", "אֵין", "לִי", "עֵדִים", "הָבֵא", "רְאָיָה", "אָמַר", "אֵין", "לִי", "רְאָיָה", "רָאָה", "שֶׁמִּתְחַיֵיב", "בַּדִּין", "וְאָמַר", "קִרְבוּ", "פְלוֹנִי", "וּפְלוֹנִי", "וְהַעִידוּנִי", "אוֹ", "שֶׁהוֹצִיא", "רְאָיָה", "מִתּוֹךְ", "אֲפֻנְדָּתוֹ", "הֲרֵי", "זֶה", "אֵינוֹ", "כְלוּם:"]

abbrev accepted (rsgView didNotKnow : Bool) : Bool := rsgView && didNotKnow

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 25).take 5 = ["אָמַר", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 19).take 5 = ["וּמָצָא", "עֵדִים", "הֲרֵי", "זֶה", "אֵינוֹ"]) ∧
    (accepted false k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 30).take 8 = ["מַה", "יַּעֲשֶׂה", "לֹא", "הָיָה", "יוֹדֵעַ", "שֶׁיֵּשׁ", "לוֹ", "עֵדִים"]) ∧
    (accepted true k = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.WitnessesFoundLater
