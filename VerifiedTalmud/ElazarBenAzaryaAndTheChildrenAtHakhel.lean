import VerifiedTalmud.Catalog
/-! 1:1:3. In the sermon reported to Rabbi Yehoshua, the roles first assigned to men and women leave precisely the children in the assembly still requiring an explanation. If exactly one further group is to complete the two explanations, that group must be the children. Rabbi Elazar ben Azarya explains their presence by the reward for those who bring them. -/
namespace Talmud.ElazarBenAzaryaAndTheChildrenAtHakhel
open Catalog

def words : List String := ["דְּתַנֵּי.", "מַעֲשֶׂה", "בְרִבִּי", "יוֹחָנַן", "בֶּן", "בְּרוֹקָה", "וְרִבִּי", "אֶלְעָזָר", "חַסְמָא", "שֶׁהָיוּ", "מְהַלְּכִין", "מִיַּבְנֶה", "לְלוֹד", "וְהִקְבִּילוּ", "רִבִּי", "יְהוֹשֻׁעַ", "בִּבְקִיעִין.", "אָמַר", "לָהֶן.", "מַה", "חִידּוּשׁ", "הָיָה", "לָכֶם", "בְּבֵית", "הַמִּדִרָשׁ", "הַיּוֹם.", "אָמְרוּ", "לוֹ.", "הַכֹּל", "תַּלְמִידֶיךָ", "וּמֵימֶיךָ", "אָנוּ", "שׁוֹתִין.", "אָמַר", "לָהֶן.", "אַף", "עַל", "פִּי", "כֵן", "אֵי", "אֶיפְשַׁר", "לְבֵית", "הַמִּדְרַשׁ", "שֶׁלֹּא", "יְהֵא", "בוֹ", "דָבָר", "חָדָשׁ", "בְּכָל", "יוֹם.", "מִי", "שָׁבַת", "שָׁם.", "אָמְרוּ", "לוֹ.", "רִבִּי", "לָעְזָר", "בֶּן", "עֲזַרְיָה.", "מֶה", "הָיתָה", "פַרְשָׁתוֹ.", "הַקְהֵל", "אֶת", "הָעָם", "הָאֲנָשִׁים", "וְהַנָּשִׁים", "וְהַטַּף.", "פַּתַח", "בָּהּ", "אָמַר.", "הוֹאִיל", "וְהָאֲנָשִׁים", "בָּאִין", "לִלְמֹד", "וְהַנָּשִׁים", "לְשְׁמוֹעַ.", "הַטָּף", "לָמָּה", "בָא.", "אֶלָּא", "כְדֵי", "לִיתֵּן", "שָׂכָר", "לִמְבִיאֵיהֶן.", "אָמַר", "לָהֶן.", "אֵין", "הַדּוֹר", "יָתוֹם", "שֶׁרִבִּי", "לָעְזָר", "בֶּן", "עֲזַרְיָה", "בְתוֹכוֹ."]

inductive Group where
  | men | women | children
  deriving DecidableEq
def explained (x : Group) := x = .men ∨ x = .women
def assembled (x : Group) := explained x ∨ x = .children

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-berokah» then decide ((words.drop 2).take 4 = ["בְרִבִּי", "יוֹחָנַן", "בֶּן", "בְּרוֹקָה"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 14).take 2 = ["רִבִּי", "יְהוֹשֻׁעַ"]) else
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 55).take 4 = ["רִבִּי", "לָעְזָר", "בֶּן", "עֲזַרְיָה."]) else
  false

theorem textualCase (x : Group) :
    (inPassage «rabbi-yohanan-b-berokah» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 62).take 6 = ["הַקְהֵל", "אֶת", "הָעָם", "הָאֲנָשִׁים", "וְהַנָּשִׁים", "וְהַטַּף."] ∧
     (words.drop 71).take 6 = ["הוֹאִיל", "וְהָאֲנָשִׁים", "בָּאִין", "לִלְמֹד", "וְהַנָּשִׁים", "לְשְׁמוֹעַ."]) ∧
    ((assembled x ∧ ¬ explained x) ↔ x = .children) := by
  refine ⟨by decide, ?_⟩
  cases x <;> unfold assembled explained <;> decide

theorem consequence (y : Group) :
    (inPassage «rabbi-yohanan-b-berokah» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 77).take 3 = ["הַטָּף", "לָמָּה", "בָא."] ∧
     (words.drop 80).take 5 = ["אֶלָּא", "כְדֵי", "לִיתֵּן", "שָׂכָר", "לִמְבִיאֵיהֶן."]) ∧
    ((∀ x, assembled x ↔ explained x ∨ x = y) ↔ y = .children) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    have h1 := (h .children).mp (Or.inr rfl)
    exact (h1.resolve_left ((textualCase .children).2.mpr rfl).2).symm
  · rintro rfl; exact fun _ => Iff.rfl

end Talmud.ElazarBenAzaryaAndTheChildrenAtHakhel
