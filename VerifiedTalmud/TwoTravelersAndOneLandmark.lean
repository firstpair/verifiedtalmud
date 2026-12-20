import VerifiedTalmud.Catalog
/-! 4:7:2. Assume a sufficiently specific point of rest. Isolate the case of exactly one informed traveler, for which the text explicitly permits travel in either pairing order. Use the two legs of the preceding rule and take a common onward leg. On an axis the stated two-thousand-cubit reach is shared by the circular view of Ḥanina ben Antigonos and the square view. Ignore any gain at the corners. -/
namespace Talmud.TwoTravelersAndOneLandmark
open Catalog

def words : List String := ["הלכה:", "הָיָה", "אֶחָד", "מַכִּיר", "וְאֶחָד", "שֶׁאֵינוֹ", "מַכִּיר.", "זֶה", "שֶׂהוּא", "מַכִּיר", "מְהַלֵּךְ", "עִם", "זֶהּ", "שֶׁאֵינוֹ", "מַכִּיר.", "וְזֶהּ", "שֶׁאֵינוֹ", "מַכִּיר", "מְהַלֵּךְ", "עִם", "זֶה", "שֶׂהוּא", "מַכִּיר."]
def context4s7p1 : List String := ["משנה:", "מִי", "שֶׁבָּא", "בַדֶּרֶךְ", "וְהָיָה", "יָרֵא", "שֶׁמָּא", "תֶּחֱשָׁךְ", "וְהָיָה", "מַכִּיר", "אִילָן", "אוֹ", "גָדֵר", "אוֹמֵר", "שְׁבִיתָתִי", "תַּחְתָּיו", "לֹא", "אָמַר", "כְּלוּם.", "שְׁבִיתָתִי", "בְעִיקָּרוֹ", "מְהַלֵּךְ", "מִמְּקוֹם", "רַגְלָיו", "וְעַד", "עִיקָּרוֹ", "אַלְפַּיִים", "אַמָּה", "וּמֵעִיקָּרוֹ", "וְעַד", "בֵּיתוֹ", "אַלְפַּיִים", "אַמָּה.", "נִמְצָא", "מְהַלֵּךְ", "מִשֶּׁחָשֵׁכָה", "אַרְבַּעַת", "אֲלָפִים", "אַמַּה:", "אִם", "אֵינוֹ", "מַכִּיר", "אוֹ", "אֵינוֹ", "בָקִי", "בַהֲלָכָה", "וְאָמַר", "שְׁבִיתָתִי", "בִמְקוֹמִי", "זָכָה", "לוֹ", "מְקוֹמוֹ", "אַלְפַּיִים", "אַמָּה", "לְכָל", "רוּחַ.", "עֲגוּלּוֹת", "דִּבְרֵי", "רַבִּי", "חֲנַנְיָה", "בֶּן", "אַנְטִיגְנוֹס.", "וַחֲכָמִים", "אוֹמְרִים", "מְרוּבָּעוֹת", "כְּטַבֻלָא", "מְרוֹבַּעַת", "כְּדֵי", "שֶׁיְהֵא", "נִשְׂכָּר", "אֶת", "הָזָּוִיוֹת:"]


def paired (a b : Bool) := (a && !b) || (b && !a)
def shareRoad (legA legB onward : Nat) :=
  max legA legB ≤ 2000 ∧ onward ≤ 2000

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-antigonos» then decide ((context4s7p1.drop 57).take 5 = ["דִּבְרֵי", "רַבִּי", "חֲנַנְיָה", "בֶּן", "אַנְטִיגְנוֹס."]) else
  false

theorem reciprocity (a b : Bool) :
    ((context4s7p1.drop 19).take 9 = ["שְׁבִיתָתִי", "בְעִיקָּרוֹ", "מְהַלֵּךְ", "מִמְּקוֹם", "רַגְלָיו", "וְעַד", "עִיקָּרוֹ", "אַלְפַּיִים", "אַמָּה"] ∧
     (words.drop 7).take 8 = ["זֶה", "שֶׂהוּא", "מַכִּיר", "מְהַלֵּךְ", "עִם", "זֶהּ", "שֶׁאֵינוֹ", "מַכִּיר."] ∧
     (words.drop 15).take 8 = ["וְזֶהּ", "שֶׁאֵינוֹ", "מַכִּיר", "מְהַלֵּךְ", "עִם", "זֶה", "שֶׂהוּא", "מַכִּיר."]) ∧
    (paired a b = paired b a ∧ (paired a b = true ↔ a ≠ b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem commonRoute (a b c : Nat) :
    (inPassage «rabbi-hanina-b-antigonos» = true ∧
     (context4s7p1.drop 19).take 9 = ["שְׁבִיתָתִי", "בְעִיקָּרוֹ", "מְהַלֵּךְ", "מִמְּקוֹם", "רַגְלָיו", "וְעַד", "עִיקָּרוֹ", "אַלְפַּיִים", "אַמָּה"] ∧
     (context4s7p1.drop 62).take 3 = ["וַחֲכָמִים", "אוֹמְרִים", "מְרוּבָּעוֹת"] ∧
     (words.drop 1).take 6 = ["הָיָה", "אֶחָד", "מַכִּיר", "וְאֶחָד", "שֶׁאֵינוֹ", "מַכִּיר."]) ∧
    (shareRoad a b c → a+c ≤ 4000 ∧ b+c ≤ 4000 ∧ (a+c = 4000 → a = 2000 ∧ c = 2000)) := by
  refine ⟨by decide, ?_⟩
  unfold shareRoad
  omega

end Talmud.TwoTravelersAndOneLandmark
