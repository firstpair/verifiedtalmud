import VerifiedTalmud.Catalog
/-! 8:7:3–4. Keep three accounts separate. The family claiming descent from Ornan received a single allocation in talents, Hillel supplied one horse with an attendant, and Galilee supplied meat daily. Count deliveries for the elder’s table including company, without inferring individual consumption. -/
namespace Talmud.SupportInJerusalemAndGalilee
open Catalog

def paragraph3 : List String := ["מִשְפַּחַת", "אנטבילא", "הָיְתָה", "בִּירוּשָׁלִַם", "וְהָיְיתָה", "מִתְיַיחֶסֶת", "שֶׁל", "אָרְנָן", "הַיְּבוּסִי.", "פַּעַם", "אַחַת", "פָּסְקוּ", "לָהֶן", "חֲכָמִים", "שֵׁשׁ", "מֵאוֹת", "כִּיכְּרֵי", "זָהָב", "שֶׁלֹּא", "לְהוֹצִיאָן", "חוּץ", "לִירוּשְׁלִַם", "דַּהֲווֹן", "דָּרְשִׁין", "בִּשְׁעָרֶיךָ", "בִּשְׁעָרֶיךָ", "לְרַבּוֹת", "יְרוּשָׁלִַם."]
def paragraph4 : List String := ["וְהָתַנִּי", "מַעֲשֶׂה", "בְּהִלֵּל", "הַזָּקֵן", "שֶׁלָּקַח", "לְעָנִי", "בֶּן", "טוֹבִים", "סוּס", "אֶחָד", "לְהִתְעַמֵּל", "בּוֹ", "וְעֶבֶד", "לְשַׁמְּשׁוֹ.", "שׁוּב", "מַעֲשֶׂה", "בְּאַנְשֵׁי", "הַגָּלִיל", "שֶׁהָיוּ", "מַעֲלִין", "לְזָקֵן", "אֶחָד", "לִיטְרָא", "בָּשָׂר", "פִּי", "צִפּוֹרִין", "בְּכָל", "יוֹם.", "וְאֵיפְשָׁר", "כֵּן", "אֶלָּא", "דְלֹא", "הֲוָה", "אֲכַל", "עִם", "חוֹרָנִין."]

def words : List String := paragraph3 ++ paragraph4
abbrev allocations (days : Nat) := (600,1,days)

def inPassage (p : Person) : Bool :=
  if p = «araunah» then decide ((words.drop 7).take 2 = ["אָרְנָן", "הַיְּבוּסִי."]) else
  if p = «hillel» then decide ((words.drop 30).take 2 = ["בְּהִלֵּל", "הַזָּקֵן"]) else
  false

theorem textualCase (d n : Nat) :
    (inPassage «araunah» = true ∧
     inPassage «hillel» = true ∧
     (words.drop 6).take 3 = ["שֶׁל", "אָרְנָן", "הַיְּבוּסִי."] ∧
     (words.drop 14).take 8 = ["שֵׁשׁ", "מֵאוֹת", "כִּיכְּרֵי", "זָהָב", "שֶׁלֹּא", "לְהוֹצִיאָן", "חוּץ", "לִירוּשְׁלִַם"] ∧
     (words.drop 30).take 12 = ["בְּהִלֵּל", "הַזָּקֵן", "שֶׁלָּקַח", "לְעָנִי", "בֶּן", "טוֹבִים", "סוּס", "אֶחָד", "לְהִתְעַמֵּל", "בּוֹ", "וְעֶבֶד", "לְשַׁמְּשׁוֹ."]) ∧
    ((allocations (d+n)).1 = (allocations d).1 ∧ (allocations (d+n)).2.1 = (allocations d).2.1) := by
  refine ⟨by decide, ?_⟩
  exact ⟨rfl,rfl⟩

theorem consequence (d n : Nat) :
    (inPassage «araunah» = true ∧
     inPassage «hillel» = true ∧
     (words.drop 44).take 12 = ["בְּאַנְשֵׁי", "הַגָּלִיל", "שֶׁהָיוּ", "מַעֲלִין", "לְזָקֵן", "אֶחָד", "לִיטְרָא", "בָּשָׂר", "פִּי", "צִפּוֹרִין", "בְּכָל", "יוֹם."] ∧
     (words.drop 59).take 5 = ["דְלֹא", "הֲוָה", "אֲכַל", "עִם", "חוֹרָנִין."]) ∧
    ((allocations (d+n)).2.2 - (allocations d).2.2 = n) := by
  refine ⟨by decide, ?_⟩
  simp

end Talmud.SupportInJerusalemAndGalilee
