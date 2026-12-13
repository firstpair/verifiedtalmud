import VerifiedTalmud.Catalog
/-! 5:2:5. The discussion compares the bath ruling reported by Rabbi Abbahu in Rabbi Yoḥanan’s name with teruma. No positive number of added units can satisfy the hundredfold condition in a stock of forty. If the present mixture has at least a hundred ordinary measures per unit of teruma, one more unit can be covered exactly when at least a hundred measures are still unallocated. -/
namespace Talmud.MikvehAndTerumaRatios
open Catalog

def words : List String := ["תַּנֵּי", "רָבַת", "הַתְּרוּמָה", "נַעֲשֶׂה", "כְמַרְבֵּה", "מֵזִיד.", "וְהָא", "תַנִּינָן", "הָיוּ", "בּוֹ", "אַרְבָּעִים", "סְאָה", "נָטַל", "סְאָה", "וְנָתַן", "סְאָה", "כָּשֵׁר.", "עַד", "הֵיכָן.", "רִבִּי", "אִיסִּי", "בְשֵׁם", "רִבִּי", "מָנָא", "בַּר", "תַּנְחוּם", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "עַד", "רוּבּוֹ", "שֶׁל", "מִקְוֶה.", "וָכָא", "אַתְּ", "אָמַר", "הָכֵין.", "תַּמָּן", "הָיָה", "בּוֹ", "רוֹב", "וְאַתְּ", "מַרְבֶּה", "עָלָיו", "וְהוּא", "כָשֵׁר.", "בְּרַם", "הָכָא", "כָּל", "סְאָה", "וּסְאָה", "צְרִיכָה", "מֵאָה", "סְאָה.", "אָמַר", "רִבִּי", "יוֹסֵי", "זֹאת", "אוֹמֶרֶת", "דָּבָר", "שֶׁהוּא", "בָטֶל", "דְּבַר", "תּוֹרָה", "מְעוֹרֵר", "אֶת", "מִינוֹ", "לֵיאָסֵר."]

def hundredfold (ordinary added : Nat) := 100*added ≤ ordinary

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 26).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 29).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rebbi-mana-b-tanhum» then decide ((words.drop 22).take 4 = ["רִבִּי", "מָנָא", "בַּר", "תַּנְחוּם"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-mana-b-tanhum» = true ∧
     (words.drop 8).take 9 = ["הָיוּ", "בּוֹ", "אַרְבָּעִים", "סְאָה", "נָטַל", "סְאָה", "וְנָתַן", "סְאָה", "כָּשֵׁר."] ∧
     (words.drop 48).take 8 = ["בְּרַם", "הָכָא", "כָּל", "סְאָה", "וּסְאָה", "צְרִיכָה", "מֵאָה", "סְאָה."]) ∧
    (0 < n → ¬hundredfold 40 n) := by
  refine ⟨by decide, ?_⟩
  unfold hundredfold
  omega

theorem consequence (m n : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-mana-b-tanhum» = true ∧
     (words.drop 50).take 6 = ["כָּל", "סְאָה", "וּסְאָה", "צְרִיכָה", "מֵאָה", "סְאָה."]) ∧
    (hundredfold m n → (hundredfold m (n+1) ↔ 100 ≤ m - 100*n)) := by
  refine ⟨by decide, ?_⟩
  unfold hundredfold
  omega

end Talmud.MikvehAndTerumaRatios
