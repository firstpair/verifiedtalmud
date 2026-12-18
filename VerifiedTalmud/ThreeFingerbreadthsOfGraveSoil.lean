import VerifiedTalmud.Catalog
/-! 9:3:4. Isaac bar Gufta asks about the scope of the surroundings in paragraph 3. Once the category applies, use the stated three fingerbreadths as the depth and count in whole fingerbreadths. Two successive layers are measured along one depth. This models only the numerical measure in the text. -/
namespace Talmud.ThreeFingerbreadthsOfGraveSoil
open Catalog

def words : List String := ["כַּמָּה", "הוּא", "תְפוּסַת", "קֶבֶר.", "קוֹלֵף", "ג̇", "אֶצְבָּעוֹת", "עַד", "מָקוֹם", "שֶׁהַמּוֹהֵל", "יוֹרֵד."]

def context9s3p3 : List String := ["רִבִּי", "יִצְחָק", "בַּר", "גּוּפְתָּא", "בְּעָא", "קוֹמֵי", "רִבִּי", "מָנָא.", "תַּנֵּי", "אַתְּ", "אֲמַר", "מְלַקֵּט", "עֶצֶם", "עֶצֶם", "וְהַכֹּל", "טָהוֹר.", "וָכָא", "אַתְּ", "אֲמַר", "הָכֵין.", "אֲמַר", "לֵיהּ.", "אֱמוֹר", "דְּבַתְרָהּ.", "אִם", "הִתְקִינוֹ", "לְקֶבֶר", "מִתְּחִילָּה", "יֵשׁ", "לוֹ", "תְּפוּסָה."]
abbrev left1804 (removed : Nat) := 3 - removed
def inPassage (p : Person) : Bool :=
  if p = «rebbi-isaac-b-gufta» then decide ((context9s3p3.drop 0).take 4 = ["רִבִּי", "יִצְחָק", "בַּר", "גּוּפְתָּא"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rebbi-isaac-b-gufta» = true ∧
     (words.drop 0).take 4 = ["כַּמָּה", "הוּא", "תְפוּסַת", "קֶבֶר."] ∧
     (words.drop 4).take 7 = ["קוֹלֵף", "ג̇", "אֶצְבָּעוֹת", "עַד", "מָקוֹם", "שֶׁהַמּוֹהֵל", "יוֹרֵד."]) ∧
    (left1804 d = 0 ↔ 3 ≤ d) := by
  refine ⟨by decide, ?_⟩
  unfold left1804
  omega

theorem consequence (a b : Nat) :
    (inPassage «rebbi-isaac-b-gufta» = true ∧
     (words.drop 4).take 7 = ["קוֹלֵף", "ג̇", "אֶצְבָּעוֹת", "עַד", "מָקוֹם", "שֶׁהַמּוֹהֵל", "יוֹרֵד."]) ∧
    (left1804 (a+b) = left1804 a - b) := by
  refine ⟨by decide, ?_⟩
  unfold left1804
  omega

end Talmud.ThreeFingerbreadthsOfGraveSoil
