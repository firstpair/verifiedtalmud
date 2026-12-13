import VerifiedTalmud.Catalog
/-! 12:1:7. In Rabbi Yaakov bar Aḥa’s contrast, a positive amount below completion is exactly the interval accepted by the Sages’ test and excluded by Rabbi Shimon’s. For a positive target, the next single increment first attains Rabbi Shimon’s requirement exactly when the completed amount was one unit short. -/
namespace Talmud.PartialWorkAndCompletion
open Catalog

def words : List String := ["מַתְנִיתָא", "דְרִבִּי", "שִׁמְעוֹן.", "דְּתַנִּי.", "הַגּוֹרֵד", "הַקּוֹדֵחַ", "הַקּוֹצֵץ", "כָּל", "שֶׁהוּא", "בַשַּׁבָּת", "חַיָיב.", "רִבִּי", "שִׁמְעוֹן", "אוֹמֵר.", "הַגּוֹרֵד", "עַד", "שֶׁיִּגּוֹר", "כָּל", "צוֹרְכוֹ.", "הַקּוֹדֵחַ", "עַד", "שֶׁיִּקְדַּח", "כָּל", "צָרְכוֹ.", "הַקּוֹצֵץ", "עַד", "שֶׁיְּקַצֵּץ", "כָּל", "צָרְכוֹ.", "הָעוֹבֵד", "אֶת", "הָעוֹר", "עַד", "שֶׁיְּעַבֵּד", "כָּל", "צוֹרְכוֹ.", "וְאָמַר", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא.", "לֹא", "אַתְיָא", "אֶלָּא", "כְּרִבִּי", "שִׁמְעוֹן.", "דְּרִבִּי", "שִׁמְעוֹן", "לֹא", "עָבַד", "מִקְצַת", "מְלָאכָה", "כְכוּלָּהּ.", "וְרַבָּנִן", "עָבְדִין", "מִקְצַת", "מְלָאכָה", "כְכוּלָּהּ."]

def anyWork (n : Nat) := 0 < n
def complete (n target : Nat) := target ≤ n

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 37).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא."]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 11).take 2 = ["רִבִּי", "שִׁמְעוֹן"]) else
  false

theorem textualCase (n t : Nat) :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 46).take 7 = ["דְּרִבִּי", "שִׁמְעוֹן", "לֹא", "עָבַד", "מִקְצַת", "מְלָאכָה", "כְכוּלָּהּ."] ∧
     (words.drop 53).take 5 = ["וְרַבָּנִן", "עָבְדִין", "מִקְצַת", "מְלָאכָה", "כְכוּלָּהּ."]) ∧
    ((anyWork n ∧ ¬complete n t) ↔ 0 < n ∧ n < t) := by
  refine ⟨by decide, ?_⟩
  unfold anyWork complete
  omega

theorem consequence (n t : Nat) :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 19).take 5 = ["הַקּוֹדֵחַ", "עַד", "שֶׁיִּקְדַּח", "כָּל", "צָרְכוֹ."] ∧
     (words.drop 24).take 5 = ["הַקּוֹצֵץ", "עַד", "שֶׁיְּקַצֵּץ", "כָּל", "צָרְכוֹ."]) ∧
    (0 < t → ((¬complete n t ∧ complete (n+1) t) ↔ n+1=t)) := by
  refine ⟨by decide, ?_⟩
  unfold complete
  omega

end Talmud.PartialWorkAndCompletion
