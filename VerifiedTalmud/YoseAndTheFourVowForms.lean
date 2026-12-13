import VerifiedTalmud.Catalog
/-! 11:1:1–2. Rabbi Yose rejects the classification as personal suffering. With the two grounds stated in the Gemara, the remaining issue for any one of these vows is exactly the relationship ground. Without an additional claim about the relationship ground, rejecting personal suffering for every form permits any assignment of results to the four forms. The proof is a statement about what the premises alone determine. -/
namespace Talmud.YoseAndTheFourVowForms
open Catalog

def paragraph1 : List String := ["משנה:", "אֵילּוּ", "נְדָרִים", "שֶׁהוּא", "מֵיפֵר.", "דְּבָרִים", "שֶׁיֵּשׁ", "בָּהֶן", "עִינּוּי", "נֶפֶשׁ", "אִם", "אֶרְחַץ", "וְאִם", "לֹא", "אֶרְחַץ", "אִם", "אֶתְקַשֵּׁט", "וְאִם", "לֹא", "אֶתְקַשֵּׁט.", "אָמַר", "רִבִּי", "יוֹסֵי", "אֵין", "אֵילּוּ", "נִדְרֵי", "עִינּוּי", "נֶפֶשׁ."]
def paragraph2 : List String := ["הלכה:", "אֵילּוּ", "נְדָרִים", "שֶׁהוּא", "מֵיפֵר", "כול׳.", "כְּתִיב", "כָּל", "נֵדֶר", "וְכָל", "שְׁבוּעַת", "אִסָּר", "לַעֲנוֹת", "נָפֶשׁ.", "אֵין", "לִי", "אֶלָּא", "נְדָרִים", "שֶׁיֵּשׁ", "בָּהֶן", "עִינּוּי", "נֶפֶשׁ.", "נְדָרִים", "שֶׁבֵּינוֹ", "לְבֵינָהּ", "מְנַיִין.", "בֵּין", "אִישׁ", "לְאִשְׁתּוֹ.", "עַד", "כְּדוֹן", "בְּבַעַל.", "בָּאָב", "מְנַיִין.", "מַה", "הַבַּעַל", "אֵינוֹ", "מֵיפֵר", "אֶלָּא", "נְדָרִים", "שֶׁיֵּשׁ", "בָּהֶן", "עִינּוּי", "נֶפֶשׁ", "וּנְדָרִים", "שֶׁבֵּינוֹ", "לְבֵינָהּ.", "אַף", "הָאָב", "אֵינוֹ", "מֵיפֵר", "אֶלָּא", "נְדָרִים", "שֶׁיֵּשׁ", "בָּהֶן", "עִינּוּי", "נֶפֶשׁ", "וּנְדָרִים", "שֶׁבֵּינוֹ", "לְבֵינָהּ."]

def words : List String := paragraph1 ++ paragraph2
def included (suffering relation : Bool) := suffering || relation

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 21).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 10).take 10 = ["אִם", "אֶרְחַץ", "וְאִם", "לֹא", "אֶרְחַץ", "אִם", "אֶתְקַשֵּׁט", "וְאִם", "לֹא", "אֶתְקַשֵּׁט."] ∧
     (words.drop 23).take 5 = ["אֵין", "אֵילּוּ", "נִדְרֵי", "עִינּוּי", "נֶפֶשׁ."] ∧
     (words.drop 50).take 4 = ["נְדָרִים", "שֶׁבֵּינוֹ", "לְבֵינָהּ", "מְנַיִין."]) ∧
    (included false r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 42).take 8 = ["אֵין", "לִי", "אֶלָּא", "נְדָרִים", "שֶׁיֵּשׁ", "בָּהֶן", "עִינּוּי", "נֶפֶשׁ."] ∧
     (words.drop 54).take 3 = ["בֵּין", "אִישׁ", "לְאִשְׁתּוֹ."]) ∧
    (∀ intended : Fin 4 → Bool, ∃ relation : Fin 4 → Bool, ∀ v, included false (relation v) = intended v) := by
  refine ⟨by decide, ?_⟩
  intro t; exact ⟨t, fun _ => rfl⟩

end Talmud.YoseAndTheFourVowForms
