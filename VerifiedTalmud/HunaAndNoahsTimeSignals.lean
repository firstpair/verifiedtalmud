import VerifiedTalmud.Catalog
/-! 1:1:7. In Rav Huna’s report about lamps and the comparison with Noah’s gems, dim and bright map to day and night in the same order. The two signs yield the same time exactly if their appearances agree. Read the narrative as distinguishing two feeding times. Whatever the observed signal, animals assigned to opposite times cannot both be due and exactly one group is due. -/
namespace Talmud.HunaAndNoahsTimeSignals
open Catalog

def words : List String := ["מְבוֹאוֹת", "הָאֲפֵילִין", "מָהוּ", "שֶׁיְּהֵא", "צָרִיךְ", "לְבוֹדְקָן", "כַּתְּחִילָּה", "לְאוֹר", "הַנֵּר.", "מִילֵּיהוֹן", "דְּרַבָּנִין", "אָמְרִין.", "לֹא", "כְמַה", "דְהוּא", "מִנְהַר", "בַּלַּיְלִיָּא", "הוּא", "מִנְהַר", "בַּיְּמָמָא.", "דְּאָמַר", "רַב", "הוּנָא.", "כַּד", "הֲוִינָן", "עָרָקִין", "בְּאִילֵּין", "בּוֹטִיתָא", "דְּסִדְרָא", "רַבָּא", "הָיוּ", "מַדְלִיקִין", "עָלֵינוּ", "נֵירוֹת.", "בְּשָׁעָה", "שֶׁהָיוּ", "כֵיהִים", "הָיִינוּ", "יוֹדְעִין", "שֶׁהוּא", "יוֹם.", "וּבְשָׁעָה", "שֶׁהָיוּ", "מַבְהִיקִין", "הָיִינוּ", "יוֹדְעִין", "שֶׁהוּא", "לַיְלָה.", "וַתְיָיא", "כַיי", "דָמַר", "רִבִּי", "אַחֲוָוא", "בַּר", "זְעִירָא.", "נֹחַ", "בִּכְנִיסָתוֹ", "לַתֵּיבָה", "הִכְנִיס", "עִמּוֹ", "אֲבָנִים", "טוֹבוֹת", "וּמַרְגָּלִיּוֹת.", "בְּשָׁעָה", "שֶׁהָיוּ", "כֵיהוֹת", "הָיָה", "יוֹדֵעַ", "שֶׁהוּא", "יוֹם.", "וּבְשָׁעָה", "שֶׁהָיוּ", "מַבְהִיקוֹת", "הָיָה", "יוֹדֵעַ", "שֶׁהוּא", "לַיְלָה.", "לָמָּה.", "יֵשׁ", "חַיָּה", "אוֹכֶלֶת", "בַּיּוֹם", "וְיֵשׁ", "חַיָּה", "אוֹכֶלֶת", "בַּלַּיְלָה.", "וְהָא", "כְתִיב", "צוֹהַר", "תַּעֲשֶׂה", "לַתֵּיבָה.", "כְּמָאן", "דְּאָמַר.", "לֹא", "שִׁימְשׁוּ", "הַמַּזָּלוֹת", "בִּשְׁנַת", "הַמַּבּוּל."]

inductive Light where
 | dim | bright
 deriving DecidableEq
def indicatesNight (x : Light) := x = .bright
def scheduled (eatsAtNight : Bool) (x : Light) :=
  (eatsAtNight = true ↔ indicatesNight x)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 21).take 2 = ["רַב", "הוּנָא."]) else
  if p = «noah» then decide ((words.drop 55).take 1 = ["נֹחַ"]) else
  false

theorem textualCase (a b : Light) :
    (inPassage «rav-huna» = true ∧
     inPassage «noah» = true ∧
     (words.drop 34).take 7 = ["בְּשָׁעָה", "שֶׁהָיוּ", "כֵיהִים", "הָיִינוּ", "יוֹדְעִין", "שֶׁהוּא", "יוֹם."] ∧
     (words.drop 55).take 8 = ["נֹחַ", "בִּכְנִיסָתוֹ", "לַתֵּיבָה", "הִכְנִיס", "עִמּוֹ", "אֲבָנִים", "טוֹבוֹת", "וּמַרְגָּלִיּוֹת."] ∧
     (words.drop 70).take 7 = ["וּבְשָׁעָה", "שֶׁהָיוּ", "מַבְהִיקוֹת", "הָיָה", "יוֹדֵעַ", "שֶׁהוּא", "לַיְלָה."]) ∧
    ((indicatesNight a ↔ indicatesNight b) ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> unfold indicatesNight <;> decide

theorem consequence (x : Light) :
    (inPassage «rav-huna» = true ∧
     inPassage «noah» = true ∧
     (words.drop 78).take 8 = ["יֵשׁ", "חַיָּה", "אוֹכֶלֶת", "בַּיּוֹם", "וְיֵשׁ", "חַיָּה", "אוֹכֶלֶת", "בַּלַּיְלָה."] ∧
     (words.drop 93).take 5 = ["לֹא", "שִׁימְשׁוּ", "הַמַּזָּלוֹת", "בִּשְׁנַת", "הַמַּבּוּל."]) ∧
    (scheduled true x ↔ ¬ scheduled false x) := by
  refine ⟨by decide, ?_⟩
  cases x <;> unfold scheduled indicatesNight <;> decide

end Talmud.HunaAndNoahsTimeSignals
