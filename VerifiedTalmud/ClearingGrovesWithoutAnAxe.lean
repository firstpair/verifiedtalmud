import VerifiedTalmud.Catalog
/-! 4:4:4–6. Abba Shaul permits cutting near the ground, the first flag, on condition that no axe is used, the second flag. The Halakhah limits the Mishnah’s levelling to three through nine trees; one or two is only thinning. -/
namespace Talmud.ClearingGrovesWithoutAnAxe
open Catalog

def paragraph4 : List String := ["תַּנֵּי", "אַבָּא", "שָׁאוּל", "אוֹמֵר", "מְבַדִּין", "בְּחֻרְשִׁים", "וְגוֹמֵם", "הָאָרֶץ", "וּבִלְבַד", "שֶׁלֹּא", "יִקּוֹץ", "בְּקַרְדוֹם.", "אֵין", "בּוֹדְקִין", "אֶת", "הַזְּרָעִים", "בָּאֲדָמָה", "בֶּעָצִיץ", "אֲבָל", "בּוֹדְקִין", "אוֹתוֹ", "בִּגְלָלִים", "בֶּעָצִיץ.", "וְשׁוֹרִין", "אוֹתָן", "בַּשְּׁבִיעִית", "לְמוֹצָאֵי", "שְׁבִיעִית", "וּמְקַיְימִין", "אֶת", "הָאַלּוֹוִי", "בְּרֹאשׁ", "הַגַּג", "וְלֹא", "מַשְׁקִין", "אוֹתָן.", "אֵין", "תּוֹלִין", "תּוֹבִין", "בִּתְאֵינָה.", "כֵּיצַד", "הוּא", "עוֹשֶׂה", "מַיְיתֵי", "יִיחוּר", "דִּתְאֵינָה", "שְׂטַר", "וְתָלֵי", "בָהּ", "וְאָמַר", "לָהּ", "הָדָא", "עָבְדָה", "וְאַתּ", "לֵית", "אַתְּ", "עָבְדָה.", "וְלֹא", "כֵן", "תַּנֵּי", "אִילָן", "שֶׁהוּא", "מְנַבֵּל", "פֵּירוֹתָיו", "סוֹקְרִין", "אוֹתוֹ", "בְסִיקְרָא", "וּמַטְעִינִין", "אוֹתוֹ", "אֲבָנַים", "וּמְבַהֲתִין", "לֵיהּ", "דְּיַעֲבִיד.", "אָמְרֵי", "תַמָּן", "דְּלָא", "יַתִּיר", "פֵּירוֹתָיו.", "בְּרַם", "הָכָא", "דְּיַעֲבִיד", "כַּתְּחִילָּה."]
def paragraph5 : List String := ["אֵין", "מַרְכִּיבִין", "דְּקָלִים", "מִפְּנֵי", "שֶׁהִיא", "עֲבוֹדָה.", "שֶׁלֹּא", "תֹאמַר", "הוֹאִיל", "וְהוּא", "רוֹבָהּ", "שָׁרֵי", "הוּא.", "לְפוּם", "כֵּן", "צָרִיךְ", "מֵימַר", "אָסוּר."]
def paragraph6 : List String := ["מִשְּׁלֹשָׁה", "וְעַד", "תִשְׁעָה", "הִיא", "מַתְנִיתָה."]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev mayClear (nearGround withAxe : Bool) := nearGround && !withAxe
abbrev levelling (trees : Nat) : Prop := 3 ≤ trees ∧ trees ≤ 9

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 1).take 2 = ["אַבָּא", "שָׁאוּל"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «abba-shaul» = true ∧
     (words.drop 4).take 8 = ["מְבַדִּין", "בְּחֻרְשִׁים", "וְגוֹמֵם", "הָאָרֶץ", "וּבִלְבַד", "שֶׁלֹּא", "יִקּוֹץ", "בְּקַרְדוֹם."]) ∧
    (mayClear g true = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (n : Nat) :
    (inPassage «abba-shaul» = true ∧
     (words.drop 100).take 5 = ["מִשְּׁלֹשָׁה", "וְעַד", "תִשְׁעָה", "הִיא", "מַתְנִיתָה."]) ∧
    (levelling n → n ≠ 2 ∧ n ≠ 10) := by
  refine ⟨by decide, ?_⟩
  unfold levelling
  omega

end Talmud.ClearingGrovesWithoutAnAxe
