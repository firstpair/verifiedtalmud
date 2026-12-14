import VerifiedTalmud.Catalog
/-! 2:7:4–5. The paragraph lists three pairs before this one and this fourth pair. One member of each pair is chosen. Count each named sage once. -/
namespace Talmud.BloodShadesShown
open Catalog

def paragraph4 : List String := ["וּכְקֶרֶן", "כַּרְכּוֹם", "כַּבָּרוּר", "שֶׁבּוֹ.", "כְּלַח", "וְלֹא", "כְיָבֵשׁ.", "כָּעֶלְיוֹן", "וְלֹא", "כַתַּחְתּוֹן.", "בְּרוֹאֶה", "אֵת", "הַצֵּל", "וְלֹא", "בְרוֹאֶה", "אֶת", "הַחַמָּה.", "רִבִּי", "אַבָּהוּ", "אַיְיתִי", "קוֹמֵי", "רִבִּי", "לָעְזָר", "בְּאִילֵּין", "קוֹזְקַזְתְּהוֹן.", "אָמַר", "לֵיהּ.", "כְּבָר", "דָּהוּא", "מַרְאָיו.", "רִבִּי", "יַעֲקֹב", "בַּר", "זַבְדִּי", "אַיְיתִי", "קוֹמֵי", "רִבִּי", "אַבָּהוּ", "דַּם", "שָׂעִיר", "בָּאָדוֹם.", "וְדַם", "דָּגִים", "בְּשָׁחוֹר.", "אָמַר", "לֵיהּ.", "כְּבָר", "דָּהוּא", "מַרְאָיו."]
def paragraph5 : List String := ["וּכְמֵימֵי", "אֲדָמָה", "מִבִּקְעַת", "בֵּית", "כֶּרֶם", "מֵיצַף", "מַיִם.", "רִבִּי", "חֲנִינָה", "וְרִבִּי", "יוֹנָתָן", "תְּרֵיהוֹן", "אָמְרִין.", "מֵיצַף", "מַיִם", "עַל", "גַבֵּי", "מַטְלֵית."]

def words : List String := paragraph4 ++ paragraph5


def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 18).take 1 = ["אַבָּהוּ"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 22).take 1 = ["לָעְזָר"]) else
  if p = «rabbi-yaakov-b-zavdi» then decide ((words.drop 31).take 3 = ["יַעֲקֹב", "בַּר", "זַבְדִּי"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 57).take 1 = ["חֲנִינָה"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 59).take 1 = ["יוֹנָתָן"]) else
  false

theorem textualCase (pairs chosen rejected : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yaakov-b-zavdi» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 10).take 7 = ["בְּרוֹאֶה", "אֵת", "הַצֵּל", "וְלֹא", "בְרוֹאֶה", "אֶת", "הַחַמָּה."]) ∧
    (pairs = 4 → chosen = pairs → rejected = pairs → chosen + rejected = 8) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yaakov-b-zavdi» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 56).take 6 = ["רִבִּי", "חֲנִינָה", "וְרִבִּי", "יוֹנָתָן", "תְּרֵיהוֹן", "אָמְרִין."]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BloodShadesShown
