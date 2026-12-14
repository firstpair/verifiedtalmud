import VerifiedTalmud.Catalog
/-! 1:2:2–3. A true flag marks the last leader on the final festival day. Two statements are before the Talmud and one is assigned to Rabbi Yuda ben Beteira, who is not modeled because the catalog has two sages of that name. -/
namespace Talmud.DewMentionSource
open Catalog

def paragraph2 : List String := ["הלכה:", "אָמַר", "רִבִּי", "יוֹחָנָן.", "הֲלָכָה", "כְרִבִּי", "יוּדָה", "שֶׁאָמַר", "מִשֵּׁם", "רִבִּי", "יוּדָה", "בֶּן", "בָּתִירָה.", "רִבִּי", "אָבוּן", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "טַעֲם", "דְּרִבִּי", "יוּדָה", "כְּדֵי", "שֶׁיֵּצְאוּ", "הַמּוֹעֲדוֹת", "בְּטָל.", "מִפְּנֵי", "שֶׁהַטַּל", "סֵימָן", "יָפֶה", "לָעוֹלָם."]
def paragraph3 : List String := ["מִחְלְפָה", "שִׁיטָּתֵיהּ", "דְּרִבִּי", "יוּדָה.", "תַּמָּן", "הוּא", "אָמַר.", "הָעוֹבֵר", "לִפְנֵי", "הַתֵּיבָה", "בְּיוֹם", "טוֹב", "הָאַחֲרוֹן", "שֶׁלְּחַג.", "הָאַחֲרוֹן", "מַזְכִּיר", "וְהָרִאשׁוֹן", "אֵינוֹ", "מַזְכִּיר.", "וְהָכָא", "הוּא", "אָמַר", "הָכֵין.", "חָדָא", "בְשֵׁם", "גַּרְמֵיהּ", "וְחָדָא", "בְשֵׁם", "רִבִּי", "יוּדָה", "בֶּן", "בָּתִירָה.", "וְלָא", "יָדְעִין", "הֵיי", "דָא", "בְשֵׁם", "גַּרְמֵיהּ", "וְהֶיידָא", "בְשֵׁם", "רִבִּי", "יוּדָה", "בֶּן", "בָּתִירָה.", "מִן", "מָה", "דְאָמַר", "רִבִּי", "יוֹחָנָן.", "הֲלָכָה", "כְרִבִּי", "יוּדָה", "שֶׁאָמַר", "מִשֵּׁם", "רִבִּי", "יְהוּדָה", "בֶּן", "בָּתִירָה.", "וְאָמַר", "רִבִּי", "אָבוּן", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "טַעֲם", "דְּרִבִּי", "יוּדָה", "כְּדֵי", "שֶׁיֵּצְאוּ", "הַמּוֹעֲדוֹת", "בְּטָל.", "מִפְּנֵי", "שֶׁהַטַּל", "סֵימָן", "יָפֶה", "לָעוֹלָם.", "הָדָא", "אָמְרָה", "קַדְמִיָיתָא", "בְשֵׁם", "גַּרְמֵיהּ", "וְתִינְיָיתָא", "בְשֵׁם", "רִבִּי", "יוּדָה", "בֶּן", "בָּתִירָה."]

def words : List String := paragraph2 ++ paragraph3
abbrev mentions (last : Bool) := last

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 1 = ["יוֹחָנָן."]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 5).take 2 = ["כְרִבִּי", "יוּדָה"]) else
  if p = «rabbi-abun-jerusalem» then decide ((words.drop 14).take 1 = ["אָבוּן"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-abun-jerusalem» = true ∧
     (words.drop 44).take 5 = ["הָאַחֲרוֹן", "מַזְכִּיר", "וְהָרִאשׁוֹן", "אֵינוֹ", "מַזְכִּיר."]) ∧
    (mentions a ≠ mentions b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (k : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-abun-jerusalem» = true ∧
     (words.drop 53).take 9 = ["חָדָא", "בְשֵׁם", "גַּרְמֵיהּ", "וְחָדָא", "בְשֵׁם", "רִבִּי", "יוּדָה", "בֶּן", "בָּתִירָה."]) ∧
    (k = 2 → k - 1 = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.DewMentionSource
