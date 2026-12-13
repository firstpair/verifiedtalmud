import VerifiedTalmud.Catalog
/-! 6:1:2. Rabbi Yoḥanan distinguishes the Sages’ rule from Rabban Shimon ben Gamliel’s. In the tenant case the requirement to separate terumah before giving the share differs only for a gentile owner. Separating before giving the owner his share, when required on these facts, identifies both the Sages’ view and the ownership condition. -/
namespace Talmud.TenantAndTheOwnersShare
open Catalog

def words : List String := ["הלכה:", "אָמַר", "רִבִּי", "יוֹחָנָן", "זוּ", "דִבְרֵי", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל.", "אֲבָל", "דִּבְרֵי", "חֲכָמִים", "מִיִּשְׂרָאֵל", "חוֹלֵק", "מִן", "הַגּוֹי", "תוֹרֵם.", "וְתַנִּי", "כֵן", "הַחוֹכֵר", "שָׂדֶה", "מִן", "הַגּוֹי", "תוֹרֵם", "וְנוֹתֵן", "לוֹ.", "אָמַר", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "מַה", "אִם", "יִרְצֶה", "הַגּוֹי", "הַזֶּה", "שֶׁלֹּא", "לִתְרוֹם", "פֵּירוֹתָיו", "אֵינוֹ", "רְשַׁאי.", "אֶלָּא", "חוֹלֵק", "וּמֵנִיחַ", "לְפָנָיו."]

def separate (sages gentileOwner : Bool) := sages && gentileOwner

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 6).take 4 = ["רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל."]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 10).take 8 = ["אֲבָל", "דִּבְרֵי", "חֲכָמִים", "מִיִּשְׂרָאֵל", "חוֹלֵק", "מִן", "הַגּוֹי", "תוֹרֵם."] ∧
     (words.drop 42).take 4 = ["אֶלָּא", "חוֹלֵק", "וּמֵנִיחַ", "לְפָנָיו."]) ∧
    (separate true g ≠ separate false g ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (s g : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 20).take 7 = ["הַחוֹכֵר", "שָׂדֶה", "מִן", "הַגּוֹי", "תוֹרֵם", "וְנוֹתֵן", "לוֹ."] ∧
     (words.drop 42).take 4 = ["אֶלָּא", "חוֹלֵק", "וּמֵנִיחַ", "לְפָנָיו."]) ∧
    (separate s g = true ↔ s = true ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases g <;> decide

end Talmud.TenantAndTheOwnersShare
