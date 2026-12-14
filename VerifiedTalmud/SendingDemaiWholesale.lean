import VerifiedTalmud.Catalog
/-! 3:3:4–5. The first flag says the quantity is wholesale; the second that the produce is demay. Demay in retail quantity may not be sent. Wholesale demay was permitted because it is fenced in, so in wholesale quantity sending is allowed whatever the produce. -/
namespace Talmud.SendingDemaiWholesale
open Catalog

def paragraph4 : List String := ["כָּל", "דָּבָר", "שֶׁאֵין", "אָדָם", "רְשַׁאי", "לְמוֹכְרוֹ", "דְמַאי", "לֹא", "יִשְׁלַח", "לַחֲבֵירוֹ", "דְמַאי.", "מִידָּה", "דַקָּה", "שֶׁאֵין", "אָדָם", "רְשַׁאי", "לְמוֹכְרָהּ", "דְמַאי", "לֹא", "יִשְׁלַח", "לַחֲבֵירוֹ", "דְמַאי.", "מַידָּה", "גַסָּה", "שֶׁאָדָם", "רְשַׁאי", "לְמוֹכְרָהּ", "דְמַאי", "יִשְׁלַח", "לַחֲבֵירוֹ", "דְמַאי.", "רִבִּי", "יוֹסֵי", "מַתִּיר", "בְּוַדַּאי", "בֵּין", "דַּקָּה", "בֵּין", "גַּסָּה", "וְאוֹסֵר", "בִּדְמַאי", "בְדַקָּה."]
def paragraph5 : List String := ["רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "מִפְּנֵי", "גְּדֵירוֹ", "הִתִּירוּ", "דְּמַאי", "בְגַסָּה."]

def words : List String := paragraph4 ++ paragraph5
abbrev maySendDemai (wholesale isDemai : Bool) : Bool := !isDemai || wholesale

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 31).take 3 = ["רִבִּי", "יוֹסֵי", "מַתִּיר"]) else
  if p = «rabbi-abahu» then decide ((words.drop 42).take 3 = ["רִבִּי", "אַבָּהוּ", "בְשֵׁם"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 44).take 3 = ["בְשֵׁם", "רִבִּי", "יוֹחָנָן"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 11 = ["מִידָּה", "דַקָּה", "שֶׁאֵין", "אָדָם", "רְשַׁאי", "לְמוֹכְרָהּ", "דְמַאי", "לֹא", "יִשְׁלַח", "לַחֲבֵירוֹ", "דְמַאי."]) ∧
    (maySendDemai w true = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 47).take 5 = ["מִפְּנֵי", "גְּדֵירוֹ", "הִתִּירוּ", "דְּמַאי", "בְגַסָּה."]) ∧
    (maySendDemai true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SendingDemaiWholesale
