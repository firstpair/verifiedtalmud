import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 9:3:4. Rabbi Abbahu transmits Rabbi Yoḥanan’s preference for the reading about the child. Modeling the alternative as limited to the site, only an action extending beyond that site distinguishes the readings. If the only observation concerns the site itself, both readings agree. No procedure receiving only that decision can identify which of the two wordings was followed. -/
namespace Talmud.AbbahuAndTheScopeOfWashing
open Catalog

def words : List String := ["אֲנָן", "תַּנִּינָן.", "מַרְחִיצִין", "אֶת", "הַקָּטָן.", "תַּנֵּיי", "דְבֵית", "רַב.", "מַרְחִיצִין", "אֶת", "הַמִּילָה.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "הֲלָכָה", "כְּמִי", "שֶׁהוּא", "אוֹמֵר.", "מַרְחִיצִין", "אֶת", "הַקָּטָן.", "אָמַר", "רִבִּי", "יוֹסֵה.", "עַל", "כּוֹרְחָךְ", "אַתְּ", "אוֹמֵר.", "מַרְחִיצִין", "אֶת", "הַקָּטָן.", "תַּנֵּי", "שְׁמוּאֵל.", "לְעוֹלָם", "אֵין", "מוֹנְעִין", "לֹא", "שֶׁמֶן", "וְלֹא", "חַמִּין", "מֵעַל", "גַּבֵּי", "מַכָּה", "בַשַּׁבָּת.", "אָמַר", "רִבִּי", "יוֹסֵה.", "כָּל", "שָׁעָה", "הֲוָה", "רִבִּי", "זְעִירָא", "רִבִּי", "אוֹמֵר", "לִי.", "תְּנִי", "מַתְנִיתָךְ.", "וְלֹא", "עוֹד", "אֶלָּא", "שֶׁמְזַלְּפִין", "חַמִּים", "עַל", "גַּבֵּי", "מַכָּה", "בַשַּׁבָּת.", "אִם", "אוֹמֵר", "שֶׁמַּרְחִיצִין", "אֶת", "הַמִּילָה.", "מַה", "בֵּין", "מַכָּתוֹ", "שֶׁלְּגָדוֹל", "לְמַכָּתוֹ", "שֶׁלְּקָטָן."]

def permits (whole beyond : Bool) := whole || !beyond

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 11).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 14).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «shmuel-(amora)» then decide ((words.drop 34).take 1 = ["שְׁמוּאֵל."]) else
  if p = «rav-zera» then decide ((words.drop 52).take 2 = ["רִבִּי", "זְעִירָא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 23).take 4 = ["אָמַר", "רִבִּי", "יוֹסֵה.", "עַל"]) else
  if p = «rav» then decide ((words.drop 6).take 2 = ["דְבֵית", "רַב."]) else
  false

theorem textualCase (b : Bool) :
    (participant «rabbi-yose-b-zevida» = true ∧
     participant «rav» = true) ∧
    ((inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 2).take 3 = ["מַרְחִיצִין", "אֶת", "הַקָּטָן."] ∧
     (words.drop 8).take 3 = ["מַרְחִיצִין", "אֶת", "הַמִּילָה."] ∧
     (words.drop 73).take 6 = ["מַה", "בֵּין", "מַכָּתוֹ", "שֶׁלְּגָדוֹל", "לְמַכָּתוֹ", "שֶׁלְּקָטָן."]) ∧
    (permits true b ≠ permits false b ↔ b = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (participant «rabbi-yose-b-zevida» = true ∧
     participant «rav» = true) ∧
    ((inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 35).take 11 = ["לְעוֹלָם", "אֵין", "מוֹנְעִין", "לֹא", "שֶׁמֶן", "וְלֹא", "חַמִּין", "מֵעַל", "גַּבֵּי", "מַכָּה", "בַשַּׁבָּת."] ∧
     (words.drop 73).take 6 = ["מַה", "בֵּין", "מַכָּתוֹ", "שֶׁלְּגָדוֹל", "לְמַכָּתוֹ", "שֶׁלְּקָטָן."]) ∧
    (¬ ∃ f : Bool → Bool, ∀ r, f (permits r false) = r)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have k := (h true).symm.trans (h false); contradiction

end Talmud.AbbahuAndTheScopeOfWashing
