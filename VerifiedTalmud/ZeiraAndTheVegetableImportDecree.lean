import VerifiedTalmud.Catalog
/-! 6:8:4. Within the calendar comparison, treat the two restricted years as sensitive. An effective but discouraged intercalation requires a declaration, a sensitive year and the earlier regime. In Rabbi Zeira’s report from Rabbi Abbahu, comparing the sabbatical year with ordinary years yields equal treatment exactly once the import permission is in effect. -/
namespace Talmud.ZeiraAndTheVegetableImportDecree
open Catalog

def words : List String := ["תַּנֵּי.", "אֵין", "מְעַבְּרִין", "אֶת", "הַשָּׁנָה", "לֹא", "בַשְּׁבִיעִית", "וְלֹא", "בַמּוֹצָאֵי", "שְׁבִיעִית.", "וְאִם", "עִיבְּרוּהָ", "הֲרֵי", "זֶה", "מְעוּבֶּרֶת.", "רִבִּי", "זְעִירָא", "בְשֵׁם", "רִבִּי", "אַבָּהוּ", "אָמַר.", "עַד", "שֶׁלֹּא", "הִתִּיר", "רִבִּי", "לִיקַּח", "יָרָק", "מִחוּצָה", "לָאָרֶץ", "לָאָרֶץ.", "אֲבָל", "מִשֶּׁהִתִּיר", "רִבִּי", "לִיקַּח", "יָרָק", "מִחוּצָה", "לָאָרֶץ", "לָאָרֶץ", "הִיא", "שְׁבִיעִית", "הִיא", "שְׁאָר", "שְׁנֵי", "שָׁבוּעַ."]

def discouraged (sensitive imports : Bool) := sensitive && !imports
def effective (declared : Bool) (_sensitive _imports : Bool) := declared

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 15).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «rabbi-abahu» then decide ((words.drop 18).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabi» then decide ((words.drop 15).take 1 = ["רִבִּי"]) else
  false

theorem textualCase (d s i : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 1).take 9 = ["אֵין", "מְעַבְּרִין", "אֶת", "הַשָּׁנָה", "לֹא", "בַשְּׁבִיעִית", "וְלֹא", "בַמּוֹצָאֵי", "שְׁבִיעִית."] ∧
     (words.drop 10).take 5 = ["וְאִם", "עִיבְּרוּהָ", "הֲרֵי", "זֶה", "מְעוּבֶּרֶת."]) ∧
    ((effective d s i && discouraged s i) = true ↔ d = true ∧ s = true ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases s <;> cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 21).take 9 = ["עַד", "שֶׁלֹּא", "הִתִּיר", "רִבִּי", "לִיקַּח", "יָרָק", "מִחוּצָה", "לָאָרֶץ", "לָאָרֶץ."] ∧
     (words.drop 38).take 6 = ["הִיא", "שְׁבִיעִית", "הִיא", "שְׁאָר", "שְׁנֵי", "שָׁבוּעַ."]) ∧
    (discouraged true i = discouraged false i ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.ZeiraAndTheVegetableImportDecree
