import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 1:2:9. The report transmitted by Rabbi Yona distinguishes three time orders. When the endpoints are ordered, the mixed case occurs exactly when neither endpoint classification applies. This models chronology alone. With a boundary assigned to the later side, some threshold separates the two events exactly if their dates are distinct and correctly ordered. -/
namespace Talmud.TheThreeTimingsInYevamot
open Catalog

def words : List String := ["וְזֶה", "אֵימָתַי.", "עִיבֵּרָה", "וְיָלְדָה", "עַד", "שֶׁלֹּא", "הֵבִיאָה", "שְׁתֵי", "שְׂעָרוֹת.", "וְחָיָה", "הִיא.", "לֹא", "כֵן", "אָמַר", "רִבִּי", "רְדִיפָא", "רִבִּי", "יוֹנָה", "בְשֵׁם", "רִבִּי", "אִילָא.", "אִיתָא.", "עִיבֵּרָה", "וְיָלְדָה", "עַד", "שֶׁלֹּא", "הֵבִיאָה", "שְׁתֵי", "שְׂעָרוֹת", "הִיא", "וּבְנָהּ", "מֵתִים.", "מִשֶּׁהֵבִיאָה", "שְׁתֵי", "שְׂעָרוֹת", "הִיא", "וּבְנָהּ", "חַיִים.", "עִיבֵּרָה", "עַד", "שֶׁלֹּא", "הֵבִיאָה", "שְׁתֵי", "שְׂעָרוֹת", "וְיָלְדָה", "מִשֶּׁהֵבִיאָה", "שְׁתֵי", "שְׂעָרוֹת", "הִיא", "חָיָה", "וּבְנָהּ", "מַת.", "מַאי", "כְדוֹן.", "רִבִּי", "יִשְׁמָעֵאל", "כְּרִבִּי", "יוּדָה.", "עַד", "שֶׁיַּרְבֶּה", "שָׁחוֹר", "כְּרִבִּי", "שִׁמְעוֹן.", "עַל", "תְּנַאי", "קִידּוּשׁ", "הָרִאשׁוֹן", "וּבָעַל.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "מֵאִיר", "וְרִבִּי", "יוּדָה.", "דְּאָמְרֵי.", "בַּסִּימָנִין", "הַדָּבָר", "תָּלוּי.", "נִיחָא.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "שִׁמְעוֹן", "דּוּ", "אָמַר.", "לִכְשֶׁיּוֹסִיף", "בָּהּ", "קִינְיָין", "אֶחָד.", "מֵעַתָּה", "אֲפִילוּ", "גְדוֹלָה.", "אָמַר", "רִבִּי", "יִצְחָק.", "וְכֵינִי.", "אֶלָּא", "כְדֵי", "שֶׁלֹּא", "יִתְפָּרְצוּ", "בְּנוֹת", "יִשְׂרָאֵל", "בְּזִימָּה."]

def crosses (start sign finish : Nat) := start < sign ∧ sign ≤ finish

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 16).take 2 = ["רִבִּי", "יוֹנָה"]) else
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 19).take 2 = ["רִבִּי", "אִילָא."]) else
  false


def participant (p : Person) : Bool :=
  if p = «rebbi-redifa» then decide ((words.drop 14).take 2 = ["רִבִּי", "רְדִיפָא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 54).take 2 = ["רִבִּי", "יִשְׁמָעֵאל"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 56).take 2 = ["כְּרִבִּי", "יוּדָה."]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 61).take 2 = ["כְּרִבִּי", "שִׁמְעוֹן."]) else
  if p = «rabbi-meir» then decide ((words.drop 70).take 2 = ["דְּרִבִּי", "מֵאִיר"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 93).take 2 = ["רִבִּי", "יִצְחָק."]) else
  false

theorem textualCase (a b s : Nat) :
    (participant «rebbi-redifa» = true ∧
     participant «rabbi-yishmael-b-elisha» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «shimon-bar-yochai» = true ∧
     participant «rabbi-meir» = true ∧
     participant «rabbi-yitzhak» = true) ∧
    ((inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 22).take 7 = ["עִיבֵּרָה", "וְיָלְדָה", "עַד", "שֶׁלֹּא", "הֵבִיאָה", "שְׁתֵי", "שְׂעָרוֹת"] ∧
     (words.drop 32).take 3 = ["מִשֶּׁהֵבִיאָה", "שְׁתֵי", "שְׂעָרוֹת"] ∧
     (words.drop 38).take 10 = ["עִיבֵּרָה", "עַד", "שֶׁלֹּא", "הֵבִיאָה", "שְׁתֵי", "שְׂעָרוֹת", "וְיָלְדָה", "מִשֶּׁהֵבִיאָה", "שְׁתֵי", "שְׂעָרוֹת"]) ∧
    (a ≤ b → (crosses a s b ↔ ¬(b < s ∨ s ≤ a)))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold crosses
  omega

theorem consequence (a b : Nat) :
    (participant «rebbi-redifa» = true ∧
     participant «rabbi-yishmael-b-elisha» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «shimon-bar-yochai» = true ∧
     participant «rabbi-meir» = true ∧
     participant «rabbi-yitzhak» = true) ∧
    ((inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 38).take 10 = ["עִיבֵּרָה", "עַד", "שֶׁלֹּא", "הֵבִיאָה", "שְׁתֵי", "שְׂעָרוֹת", "וְיָלְדָה", "מִשֶּׁהֵבִיאָה", "שְׁתֵי", "שְׂעָרוֹת"]) ∧
    ((∃ s, crosses a s b) ↔ a < b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold crosses
  constructor
  · rintro ⟨s,h,k⟩
    omega
  · intro h
    exact ⟨b,h,by omega⟩

end Talmud.TheThreeTimingsInYevamot
