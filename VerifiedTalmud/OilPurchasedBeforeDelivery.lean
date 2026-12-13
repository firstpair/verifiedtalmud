import VerifiedTalmud.Catalog
/-! 4:2:5. In Rabbi Yoḥanan’s purchase discussed with Rabbi Yannai, assume payment has been made. The choice between payment and delivery as the point of transfer matters only until delivery. Rabbi Yitzḥak’s alternatives assign the loss before delivery to the buyer if money transfers ownership and otherwise to the seller. Exactly one party bears it. -/
namespace Talmud.OilPurchasedBeforeDelivery
open Catalog

def words : List String := ["רִבִּי", "יוֹחָנָן", "יְהַב", "דֵּינָרִין", "לִקְרִיבוֹי", "עַל", "מְשַׁח.", "יְקַר", "מְשַׁח.", "אָתָא", "שָׁאַל", "לְרִבִּי", "יַנַּאי.", "אָמַר", "לֵיהּ.", "מִדְּבַר", "תּוֹרָה", "מָעוֹת", "קוֹנִין.", "וְלָמָּה", "אָמְרוּ", "אֵין", "קוֹנִין.", "שֶׁלֹֹּא", "יֹאמַר", "לוֹ.", "נִשְׂרְפוּ", "חִיטֶּיךָ", "בָּעֲלִיָיה.", "רִבִּי", "שְׁמוּאֵל", "בַּר", "סוֹסַרְטַאי", "בְשֵׁם", "רִבִּי", "אַבָּהוּ.", "אִם", "אָמַר", "לוֹ.", "נִשְׂרְפוּ", "חִיטֶּיךָ", "בָּעֲלִיָיה.", "נֶאֱמָן.", "רִבִּי", "יִצְחָק", "מַקְשֵׁי.", "מַה", "נָן", "קַיָימִין.", "אִם", "בְּשֶׁקָּנוּ", "לוֹ", "מָעוֹתָיו", "שֶׁלּוֹ", "נִשְׂרְפוּ.", "וְאִי", "לֹא", "קָנוּ", "לוֹ", "מָעוֹתָיו", "שֶׁלָּזֶה", "נִשְׂרְפוּ."]

def loss (paymentTransfers delivered : Bool) := paymentTransfers || delivered

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-yannai» then decide ((words.drop 11).take 2 = ["לְרִבִּי", "יַנַּאי."]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 43).take 2 = ["רִבִּי", "יִצְחָק"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 0).take 7 = ["רִבִּי", "יוֹחָנָן", "יְהַב", "דֵּינָרִין", "לִקְרִיבוֹי", "עַל", "מְשַׁח."] ∧
     (words.drop 15).take 8 = ["מִדְּבַר", "תּוֹרָה", "מָעוֹת", "קוֹנִין.", "וְלָמָּה", "אָמְרוּ", "אֵין", "קוֹנִין."]) ∧
    (loss true d ≠ loss false d ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 49).take 13 = ["אִם", "בְּשֶׁקָּנוּ", "לוֹ", "מָעוֹתָיו", "שֶׁלּוֹ", "נִשְׂרְפוּ.", "וְאִי", "לֹא", "קָנוּ", "לוֹ", "מָעוֹתָיו", "שֶׁלָּזֶה", "נִשְׂרְפוּ."]) ∧
    (loss p false = p ∧ (!loss p false) = (!p)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.OilPurchasedBeforeDelivery
