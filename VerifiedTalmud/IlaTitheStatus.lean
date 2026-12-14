import VerifiedTalmud.Catalog
/-! 9:5:4. Model only the status argument raised before Rabbi Ila’s report in Rabbi Yoḥanan’s name. The Levite branch qualifies, while the priestly branch depends on the disputed distribution rule. Hold status fixed and switch the rule about giving tithes to priests. -/
namespace Talmud.IlaTitheStatus
open Catalog

def words : List String := ["בַּת", "לֵוִי", "מְאוֹרֶסֶת", "לְכֹהֵן.", "כָּל", "טָהוֹר", "בְּבֵיתְךָ", "יֹאכֲלֶנּוּ.", "וְלֵית", "הוּא", "גַו", "בֵּייתָהּ.", "מְעוּבֶּרֶת", "מִּכֹּהֵן.", "יְלִיד", "בַּית.", "וְאֵין", "כָּאן", "יְלִיד", "בַּיִת.", "שׁוֹמֶרֶת", "יָבָם", "לְכֹהֶן.", "כָּל", "טָהוֹר", "בְּבֵיתְךָ", "יֹאכֲלֶנּוּ.", "וְלֵית", "הוּא", "גַו", "בֵּיתָא.", "וְכֵן", "בַּת", "כֹּהֵן", "לְלֵוִי", "לֹא", "יֹאכְלוּ", "לֹא", "בַתְּרוּמָה", "וְלֹא", "בַמַּעֲשֵׂר.", "נִיחָא", "בַּתְּרוּמָה", "לֹא", "תֹאכֵל.", "בְּמַעֲשֵׂר.", "מַה", "נַפְשֵׁךְ.", "כֹּהֱנֶת", "הִיא", "תֹאכֵל.", "לְוִיָיה", "הִיא", "תֹאכֵל.", "רִבִּי", "הִילָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "כְּמָאן", "דְּאָמַר", "אֵין", "נוֹתְנִין", "מַעֲשֵׂר", "לִכְהוּנָּה.", "הֲוֵי", "הוּא", "דְאָמַר", "נוֹתְנִין", "מַעֲשֵׂר", "לִכְהוּנָּה."]

abbrev eligible (levite priestsReceive : Bool) := levite || priestsReceive

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 55).take 1 = ["הִילָא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 58).take 1 = ["יוֹחָנָן."]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 48).take 6 = ["כֹּהֱנֶת", "הִיא", "תֹאכֵל.", "לְוִיָיה", "הִיא", "תֹאכֵל."] ∧
     (words.drop 59).take 6 = ["כְּמָאן", "דְּאָמַר", "אֵין", "נוֹתְנִין", "מַעֲשֵׂר", "לִכְהוּנָּה."]) ∧
    ((eligible true p = true ∧ eligible false p = true) ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (levite : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 45).take 3 = ["בְּמַעֲשֵׂר.", "מַה", "נַפְשֵׁךְ."] ∧
     (words.drop 62).take 3 = ["נוֹתְנִין", "מַעֲשֵׂר", "לִכְהוּנָּה."]) ∧
    (eligible levite true ≠ eligible levite false ↔ levite = false) := by
  refine ⟨by decide, ?_⟩
  cases levite <;> decide

end Talmud.IlaTitheStatus
