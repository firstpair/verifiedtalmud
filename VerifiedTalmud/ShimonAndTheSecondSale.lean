import VerifiedTalmud.Catalog
/-! 1:2:26. Under Rabbi Shimon ben Yoḥai’s reading, relaxing the bar on a repeated sale would change the outcome only where a first sale occurred without an intervening marriage. After any positive number of additional sales the count cannot again satisfy Rabbi Shimon’s restriction, even without a marriage. -/
namespace Talmud.ShimonAndTheSecondSale
open Catalog

def words : List String := ["תַּנֵּי", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹחַי.", "כְּשֵׁם", "שֶׁאֵינוֹ", "מוֹכְרָהּ", "לְשִׁפְחוּת", "אַחַר", "אִישׁוּת", "אַף", "לֹא", "שִׁפְחוּת", "אַחַר", "שִׁפְחוּת.", "מַה", "טַעֲמֵיהּ", "דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹחַי.", "בְּבִגְדוֹ", "בָהּ.", "פַּעַם", "אַחַת", "הוּא", "בוֹגֵד", "בָּהּ", "וְאֵינוֹ", "בוֹגֵד", "בָּהּ", "פַּעַם", "שְׁנִיָיה.", "מַה", "מְקַיימִין", "רַבָּנִן", "טַעֲמָא", "דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹחַי.", "בְּבִגְדּוֹ", "בָהּ.", "מִכֵּיוָן", "שֶׁפִּירֵשׂ", "טַלִּיתוֹ", "עָלֶיהָ", "עוֹד", "אֵין", "לְאָבִיהָ", "בָּהּ", "רְשׁוּת."]

def permitted (priorMarriage : Bool) (sales : Nat) := priorMarriage = false ∧ sales = 0

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹחַי."]) else
  false

theorem textualCase (prior : Bool) (n : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 5).take 11 = ["כְּשֵׁם", "שֶׁאֵינוֹ", "מוֹכְרָהּ", "לְשִׁפְחוּת", "אַחַר", "אִישׁוּת", "אַף", "לֹא", "שִׁפְחוּת", "אַחַר", "שִׁפְחוּת."]) ∧
    ((prior = false ∧ ¬ permitted prior n) ↔ prior = false ∧ 0 < n) := by
  refine ⟨by decide, ?_⟩
  unfold permitted
  cases prior <;> simp <;> omega

theorem consequence (prior : Bool) (n k : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 24).take 10 = ["פַּעַם", "אַחַת", "הוּא", "בוֹגֵד", "בָּהּ", "וְאֵינוֹ", "בוֹגֵד", "בָּהּ", "פַּעַם", "שְׁנִיָיה."]) ∧
    (0 < k → ¬ permitted prior (n + k)) := by
  refine ⟨by decide, ?_⟩
  unfold permitted
  intro hk h
  omega

end Talmud.ShimonAndTheSecondSale
