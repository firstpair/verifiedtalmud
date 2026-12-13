import VerifiedTalmud.Catalog
/-! 2:7:10. The teaching in Rabbi Shmuel bar Naḥman’s name distinguishes younger and more mature students. In a threshold model, a change requires crossing the maturity threshold. If the first stage calls for restraint and the second for disclosure under one criterion, the second stage must lie beyond the first. -/
namespace Talmud.TeachingInStages
open Catalog

def words : List String := ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "חַלְפּוּתָא", "רִבִּי", "חַגַּי", "בְשֵׁם", "רִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָן.", "כְּבָשִׂים", "לִלְבוּשֶׁךָ", "וּמְחִיר", "שָׂדֶה", "עַתּוּדִים.", "כְּבָשִׁים", "כְּתִיב.", "הָא", "כֵיצַד.", "בְּשָׁעָה", "שֶׁתַּלְמִידִין", "קְטַנִּים", "כְּבוֹשׁ", "לִפְנֵיהֶן", "דִּבְרֵי", "תוֹרָה.", "הִגְדִּילוּ", "וְנַעֲשׂוּ", "כָעַתּוּדִים", "גַּלֵּה", "לָהֶם", "רָזֵי", "תוֹרָה.", "וְדָא", "מְסַיְיעָה", "לְמַה", "דְתַנֵּי", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹחַי.", "וְאֵלֶּה", "הַמִּשְׁפָּטִים", "אֲשֶׁר", "תָּשִׂים", "לִפְנֵיהֶם.", "מָה", "הַסִּימָה", "הַזֹּאת", "אֵינָהּ", "נִגְלֵית", "לְכָל", "בִּרְיָיה", "כָּךְ", "אֵין", "לְךָ", "רְשׁוּת", "לְשַׁקֵּעַ", "אֶת", "עַצְמָךְ", "בְּדִבְרֵי", "תוֹרָה", "אֶלָּא", "לִפְנֵי", "בְנֵי", "אָדָם", "כְּשֵׁירִין."]

def disclose (stage threshold : Nat) := threshold ≤ stage

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-chalafta» then decide ((words.drop 0).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "חַלְפּוּתָא"]) else
  if p = «rabbi-haggai» then decide ((words.drop 4).take 2 = ["רִבִּי", "חַגַּי"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 7).take 4 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָן."]) else
  false

theorem textualCase (a b t : Nat) :
    (inPassage «shimon-b-chalafta» = true ∧
     inPassage «rabbi-haggai» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 20).take 7 = ["בְּשָׁעָה", "שֶׁתַּלְמִידִין", "קְטַנִּים", "כְּבוֹשׁ", "לִפְנֵיהֶן", "דִּבְרֵי", "תוֹרָה."] ∧
     (words.drop 27).take 7 = ["הִגְדִּילוּ", "וְנַעֲשׂוּ", "כָעַתּוּדִים", "גַּלֵּה", "לָהֶם", "רָזֵי", "תוֹרָה."]) ∧
    ((¬disclose a t ∧ disclose b t) ↔ a < t ∧ t ≤ b) := by
  refine ⟨by decide, ?_⟩
  unfold disclose
  omega

theorem consequence (a b t : Nat) :
    (inPassage «shimon-b-chalafta» = true ∧
     inPassage «rabbi-haggai» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 11).take 5 = ["כְּבָשִׂים", "לִלְבוּשֶׁךָ", "וּמְחִיר", "שָׂדֶה", "עַתּוּדִים."]) ∧
    (¬disclose a t → disclose b t → a < b) := by
  refine ⟨by decide, ?_⟩
  unfold disclose
  omega

end Talmud.TeachingInStages
