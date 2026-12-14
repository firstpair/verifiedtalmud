import VerifiedTalmud.Catalog
/-! 3:5:1–2. There must be at least two stones each needing two men to carry. Even stones the plough will shake may be removed; Rebbi Yose finds this in the Mishnah. The Amora Rebbi Yose is assumed to be Rebbi Yose bar Zevida, the project’s convention. -/
namespace Talmud.StonesThePloughWillShake
open Catalog

def paragraph1 : List String := ["משנה:", "אֲבָנִים", "שֶׁזִּיעֲזָעֲתָן", "הַמַּחֲרֵישָׁה", "אוֹ", "שֶׁהָיוּ", "מְכוּסּוֹת", "וְנִתְגַּלּוּ", "אִם", "יֵשׁ", "בָּהֶן", "שְׁתַּיִם", "שֶׁל", "מַשּׂוּי", "שְׁנַיִם", "שְׁנַיִם", "הֲרֵי", "אֵלּוּ", "יִינָּטְלוּ.", "וְהַמְּסַקֵּל", "אֶת", "שָׂדֵהוּ", "נוֹטֵל", "אֶת", "הָעֶלְיוֹנוֹת", "וּמַנִּיחַ", "אֶת", "הַנּוֹגְעוֹת", "בָּאָרֶץ.", "וְכֵן", "גַּרְגִּר", "שֶׁל", "צְרוֹרוֹת", "אוֹ", "גַל", "שֶׁל", "אֲבָנִים", "נוֹטֵל", "אֶת", "הָעֶלְיוֹנוֹת", "וּמַנִּיחַ", "אֶת", "הַנּוֹגְעוֹת", "בָּאָרֶץ", "אִם", "יֵשׁ", "הַתַּחְתּוֹן", "סֶלַע", "אוֹ", "קַשׁ", "הֲרֵי", "אֵלּוּ", "יִינָּטְלוּ."]
def paragraph2 : List String := ["הלכה:", "לֹא", "סוֹף", "דָּבָר", "בְּשֶׁזִּיעֲזָעֲתָן", "הַמַּחֲרֵישָׁה", "אֶלָּא", "אֲפִילוּ", "מַחֲרֵישָׁה", "עֲתִידָה", "לְזַעְזְעָן.", "אָמַר", "רִבִּי", "יוֹסֵי", "מַתְנִיתָא", "אָמְרָה", "כֵן.", "אִם", "יֵשׁ", "בְּכָל", "אַחַת", "וְאַחַת", "שֶׁל", "מַשּׂוּי", "שְׁנַיִם", "שְׁנַיִם", "הֲרֵי", "אֵלּוּ", "יִנָּטְלוּ."]

def words : List String := paragraph1 ++ paragraph2
abbrev removable (stones carriersEach : Nat) : Prop := 2 ≤ stones ∧ 2 ≤ carriersEach
abbrev mayRemove (shakenNow ploughWillShake : Bool) := shakenNow || ploughWillShake

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 64).take 4 = ["אָמַר", "רִבִּי", "יוֹסֵי", "מַתְנִיתָא"]) else
  false

theorem textualCase (s c : Nat) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 8).take 8 = ["אִם", "יֵשׁ", "בָּהֶן", "שְׁתַּיִם", "שֶׁל", "מַשּׂוּי", "שְׁנַיִם", "שְׁנַיִם"]) ∧
    (s = 2 → c = 2 → removable s c) := by
  refine ⟨by decide, ?_⟩
  unfold removable
  omega

theorem consequence (s : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 54).take 10 = ["לֹא", "סוֹף", "דָּבָר", "בְּשֶׁזִּיעֲזָעֲתָן", "הַמַּחֲרֵישָׁה", "אֶלָּא", "אֲפִילוּ", "מַחֲרֵישָׁה", "עֲתִידָה", "לְזַעְזְעָן."]) ∧
    (mayRemove s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.StonesThePloughWillShake
