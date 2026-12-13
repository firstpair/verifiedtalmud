import VerifiedTalmud.Catalog
/-! 2:1:3. Classify a prior warning by whether it is accepted directly or only through an external object. The dispute between Rabbi Zeira and Rabbi Ila matters only on the indirect evidence alone. If the established behavior is knocking down walls itself, both rules can accept the warning without resolving indirect liability. Conversely, acceptance under both tests requires the direct ground. -/
namespace Talmud.ZeiraAndTheFallingWall
open Catalog

def words : List String := ["מַהוּ", "שֶׁתְּקַבֵּל", "הָעֲדָאָה", "בְּדָבָר", "שֶׁהוּא", "חוּץ", "לְגוּפָהּ.", "רִבִּי", "זְעִירָא", "אָמַר.", "מְקַבֶּלֶת.", "רִבִּי", "אִילָּא", "אָמַר.", "אֵינָהּ", "מְקַבֶּלֶת.", "אָמַר", "רִבִּי", "זְעִירָא.", "מַתְנִיתָה", "פְלִיגָא", "עֲלוֹי.", "שׁוֹר", "שֶׁמִּתְחַכֵּךְ", "בַּכּוֹתֶל", "וְנָפַל", "עַל", "הָאָדָם", "וַהֲרָגוֹ", "חַיָיב", "בַּכּוֹפֶר", "וּפָטוּר", "מִמִּיתָה.", "וְכִי", "יֵשׁ", "כּוֹפֶר", "בְּתָם.", "וַאֲפִילוּ", "כְרִבִּי", "אִילָּא", "לֵית", "הִיא", "פְלִיגָא.", "וְלָמָּה", "פָטוּר", "מִמִּיתָה.", "בְּשֶׁהוּעֲדָה", "לִהְיוֹת", "מַפֶּלֶת", "אֶת", "הַכְּתָלִים.", "כְּשֶׁהִפִּילָה", "אֶת", "הַכּוֹתֶל", "לֹא", "הָיָה", "אָדָם", "שָׁם."]

def established (direct indirect zeira : Bool) := direct || (indirect && zeira)

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 7).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 11).take 2 = ["רִבִּי", "אִילָּא"]) else
  false

theorem textualCase (d i : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 0).take 7 = ["מַהוּ", "שֶׁתְּקַבֵּל", "הָעֲדָאָה", "בְּדָבָר", "שֶׁהוּא", "חוּץ", "לְגוּפָהּ."] ∧
     (words.drop 10).take 1 = ["מְקַבֶּלֶת."] ∧
     (words.drop 14).take 2 = ["אֵינָהּ", "מְקַבֶּלֶת."]) ∧
    (established d i true ≠ established d i false ↔ d = false ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases i <;> decide

theorem consequence (d i : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 46).take 5 = ["בְּשֶׁהוּעֲדָה", "לִהְיוֹת", "מַפֶּלֶת", "אֶת", "הַכְּתָלִים."] ∧
     (words.drop 51).take 7 = ["כְּשֶׁהִפִּילָה", "אֶת", "הַכּוֹתֶל", "לֹא", "הָיָה", "אָדָם", "שָׁם."]) ∧
    ((established d i true && established d i false) = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases i <;> decide

end Talmud.ZeiraAndTheFallingWall
