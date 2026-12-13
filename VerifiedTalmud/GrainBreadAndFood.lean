import VerifiedTalmud.Catalog
/-! 6:1:3. For Rabbi Aḥa bar Ulla’s argument from the list, expanding the food category adds precisely items outside grain and bread that count as other food. The distinction invoked through Rabbi Yoshiya permits a denial in narrower speech alongside inclusion in a broader biblical reading only for the extra category. This models the two usages without identifying the dish. -/
namespace Talmud.GrainBreadAndFood
open Catalog

def words : List String := ["רִבִּי", "חִיָיה", "בַּר", "בָּא", "אָמַר.", "רִבִּי", "יוֹחָנָן", "אָכִיל", "חֲלִיטָא", "וְאָמַר.", "לֹא", "טְעָמִית", "מָזוֹן", "בְּהָדָא", "יוֹמָא.", "וְהָא", "תַנִּינָן.", "הַנּוֹדֵר", "מִן", "הַמָּזוֹן", "מוּתָּר", "בְּמַיִם", "וּבְמֶלַח.", "פָּתַר", "לָהּ", "רִבִּי", "יֹאשִׁיָּה", "דְאָמַר.", "הִילְכוּ", "בִּנְדָרִים", "אַחַר", "לְשׁוֹן", "תּוֹרָה.", "וּמְנַיִין", "שֶׁכָּל", "הַדְּבָרִים", "קְרוּיִין", "מָזוֹן.", "רִבִּי", "אָחָא", "בַּר", "עוּלָא", "אָמַר.", "וְעֶשֶׂר", "אֲתוֹנוֹת", "נוֹשְׂאוֹת", "בָּר", "וְלֶחֶם", "וּמָזוֹן.", "מַה", "תַלְמוּד", "לוֹמַר", "וּמָזוֹן.", "אֶלָּא", "מִיכָּן", "שֶׁכָּל", "הַדְּבָרִים", "קְרוּיִין", "מָזוֹן."]

def included (broad grain bread otherFood : Bool) := grain || bread || (broad && otherFood)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-acha-b-ulla» then decide ((words.drop 38).take 4 = ["רִבִּי", "אָחָא", "בַּר", "עוּלָא"]) else
  if p = «rabbi-yoshiah» then decide ((words.drop 25).take 2 = ["רִבִּי", "יֹאשִׁיָּה"]) else
  false

theorem textualCase (g b o : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-acha-b-ulla» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     (words.drop 43).take 6 = ["וְעֶשֶׂר", "אֲתוֹנוֹת", "נוֹשְׂאוֹת", "בָּר", "וְלֶחֶם", "וּמָזוֹן."] ∧
     (words.drop 49).take 4 = ["מַה", "תַלְמוּד", "לוֹמַר", "וּמָזוֹן."]) ∧
    (included true g b o ≠ included false g b o ↔ g = false ∧ b = false ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases b <;> cases o <;> decide

theorem consequence (g b o : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-acha-b-ulla» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     (words.drop 5).take 10 = ["רִבִּי", "יוֹחָנָן", "אָכִיל", "חֲלִיטָא", "וְאָמַר.", "לֹא", "טְעָמִית", "מָזוֹן", "בְּהָדָא", "יוֹמָא."] ∧
     (words.drop 28).take 5 = ["הִילְכוּ", "בִּנְדָרִים", "אַחַר", "לְשׁוֹן", "תּוֹרָה."]) ∧
    ((included false g b o = false ∧ included true g b o = true) ↔ g = false ∧ b = false ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases b <;> cases o <;> decide

end Talmud.GrainBreadAndFood
