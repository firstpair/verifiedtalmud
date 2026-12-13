import VerifiedTalmud.Catalog
/-! 2:1:19. Under a deposit no larger than the price, Rabbi Ḥiyya bar Yosef’s deposit-based scope is smaller than Rabbi Yoḥanan’s whole transaction exactly for a divisible purchase that is not fully paid. At positive prices the two measures agree for every positive partial or full deposit precisely for indivisible goods or a price of one smallest unit. The latter case leaves no positive partial payment. -/
namespace Talmud.HiyyaAndTheDepositOnFlaxseed
open Catalog

def words : List String := ["חַד", "בַּר", "נַשׁ", "עֵרָבוֹנָא", "יְהִיב", "לְחַבְרֵיהּ", "וְכָפַר", "בֵּיהּ", "חַבְרֵיהּ.", "רִבִּי", "בָּא", "וְרִבִּי", "הִילָא", "וְרִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "תְּלָתֵיהוֹן", "אָמְרִין.", "זֶרַע", "פִּשְׁתָּן", "הָיָה", "וּמִקְצַת", "דָּמִים", "נָתַן", "לָהּ.", "אָתָא", "עוֹבְדָא", "קוֹמֵי", "רִבִּי", "יוֹחָנָן.", "אָמַר.", "אוֹ", "יִתֵּן", "לוֹ", "בְכָל", "מִקְחוֹ", "אוֹ", "יִמְסוֹר", "אוֹתוֹ", "לְמִי", "שֶׁפָּרַע.", "רִבִּי", "חִיָיה", "בַּר", "יוֹסֵף", "אָמַר.", "אוֹ", "יִתֵּן", "לוֹ", "בְכָל", "עֵרָבוֹנָוֹ", "אוֹ", "יִמְסוֹר", "אוֹתוֹ", "לְמִי", "שֶׁפָּרַע.", "מוֹדֶה", "רִבִּי", "חִיָיה", "בַּר", "יוֹסֵף", "לְרִבִּי", "יוֹחָנָן", "בְּמִקַּח", "שֶׁאֵין", "דַּרְכּוֹ", "לְהִיקָּנוֹת", "חֶצְיָים", "כְּגוֹן", "פָּרָה", "וְטַלִּית.", "וְאִשָּׁה", "דַּרְכָּהּ", "לְהִיקָּנוֹת", "חֶצְיָין.", "רִבִּי", "חַגַּיי", "וְרִבִּי", "יוּדָן", "תְּרֵיהוֹן", "אָמְרִין.", "מִקַּח", "דַּרְכּוֹ", "לְהִיקָּנוֹת", "חֶצְיָין", "וְאִשָּׁה", "אֵין", "דַּרְכָּהּ", "לְהִקָּנוֹת", "חֶצְיָין."]

def scope (whole paid : Nat) (divisible : Bool) := if divisible then paid else whole

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 13).take 4 = ["וְרִבִּי", "יַעֲקֹב", "בַּר", "אָחָא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 29).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rav-hiyya-b-yosef» then decide ((words.drop 42).take 4 = ["רִבִּי", "חִיָיה", "בַּר", "יוֹסֵף"]) else
  if p = «rabbi-haggai» then decide ((words.drop 76).take 2 = ["רִבִּי", "חַגַּיי"]) else
  false

theorem textualCase (p d : Nat) (v : Bool) :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-hiyya-b-yosef» = true ∧
     inPassage «rabbi-haggai» = true ∧
     (words.drop 19).take 7 = ["זֶרַע", "פִּשְׁתָּן", "הָיָה", "וּמִקְצַת", "דָּמִים", "נָתַן", "לָהּ."] ∧
     (words.drop 32).take 5 = ["אוֹ", "יִתֵּן", "לוֹ", "בְכָל", "מִקְחוֹ"] ∧
     (words.drop 47).take 5 = ["אוֹ", "יִתֵּן", "לוֹ", "בְכָל", "עֵרָבוֹנָוֹ"]) ∧
    (d ≤ p → (scope p d v < p ↔ v = true ∧ d < p)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> simp [scope]

theorem consequence (p : Nat) (v : Bool) :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-hiyya-b-yosef» = true ∧
     inPassage «rabbi-haggai» = true ∧
     (words.drop 57).take 7 = ["מוֹדֶה", "רִבִּי", "חִיָיה", "בַּר", "יוֹסֵף", "לְרִבִּי", "יוֹחָנָן"] ∧
     (words.drop 69).take 3 = ["כְּגוֹן", "פָּרָה", "וְטַלִּית."]) ∧
    (0 < p → ((∀ d, 0 < d → d ≤ p → scope p d v = p) ↔ v = false ∨ p = 1)) := by
  refine ⟨by decide, ?_⟩
  intro hp; cases v
  · simp [scope]
  · simp only [scope, ite_true, Bool.true_eq_false, false_or]
    constructor
    · intro h; have e := h 1 (by decide) hp; omega
    · intro h d a b; omega

end Talmud.HiyyaAndTheDepositOnFlaxseed
