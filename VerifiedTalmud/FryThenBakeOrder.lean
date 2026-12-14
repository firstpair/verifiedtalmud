import VerifiedTalmud.Catalog
/-! 7:3:5. A true flag is the reading “baked to beauty,” a false one “baked soft.” The paragraph pairs the first with frying before baking. Rabbi’s reading is the false flag of the model. -/
namespace Talmud.FryThenBakeOrder
open Catalog

def words : List String := ["תּוּפִינֵי.", "בִּשְׁעַת", "הֲבָאָה", "תוּפִינֵי", "וְאֵין", "בַּשַּׁחֲרִית", "תּוּפִינֵי.", "וְהָא", "תַנִּינָן.", "הֶעֱמִידוּ", "עוֹשֵׂה", "חֲבִיתִּין", "לַעֲשׂוֹת", "חֲבִיתִּן.", "אָמַר", "רִבִּי", "חִיָיה", "בַּר", "אָדָא.", "לַעֲשׂוֹת", "חַמִּין", "לְרַכְּכָם.", "תּוּפִינֵי.", "רִבִּי", "יָסָא", "בְשֵׁם", "רִבִּי", "חֲנִינָה.", "מְטַגְּנָהּ", "וְאַחַר", "כָּךְ", "אוֹפֶה", "אוֹתָהּ.", "רִבִּי", "אָחָא", "בְשֵׁם", "רִבִּי", "חֲנִינָה.", "אוֹפֶה", "אוֹתָהּ", "וְאַחַר", "כָּךְ", "מְטַגְּנָהּ.", "תּוּפִינֵי.", "תּוּאֲפִינָה", "נָא.", "רִבִּי", "אָמַר.", "תּוֹפְנָהּ", "רַכָּה.", "רִבִּי", "דוֹסָא", "אָמַר.", "תּוֹפְנָהּ", "נוֹיי.", "אַתְיָין", "אֵילֵּין", "פְּלֻגְוָותָה", "כְּהִינֵּין", "פְּלֻגְוָותָה.", "מָאן", "דְּאָמַר.", "תּוֹפְנָהּ", "נוֹי.", "כְּמָאן", "דְּאָמַר.", "מְטַגְּנָהּ", "וְאַחַר", "כָּךְ", "אוֹפֶה.", "מָאן", "דְּאָמַר.", "תּוֹפְנָהּ", "רַכָּה.", "כְּמָאן", "דְּאָמַר.", "אוֹפֶה", "אוֹתָהּ", "וְאַחַר", "כָּךְ", "מְטַגְּנָהּ."]

abbrev fryFirst (beautyView : Bool) := beautyView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 24).take 1 = ["יָסָא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 27).take 1 = ["חֲנִינָה."]) else
  if p = «rabi» then decide ((words.drop 46).take 2 = ["רִבִּי", "אָמַר."]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 28).take 5 = ["מְטַגְּנָהּ", "וְאַחַר", "כָּךְ", "אוֹפֶה", "אוֹתָהּ."] ∧
     (words.drop 38).take 5 = ["אוֹפֶה", "אוֹתָהּ", "וְאַחַר", "כָּךְ", "מְטַגְּנָהּ."]) ∧
    (fryFirst v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 70).take 11 = ["מָאן", "דְּאָמַר.", "תּוֹפְנָהּ", "רַכָּה.", "כְּמָאן", "דְּאָמַר.", "אוֹפֶה", "אוֹתָהּ", "וְאַחַר", "כָּךְ", "מְטַגְּנָהּ."]) ∧
    (fryFirst false = false ∧ (fryFirst a = fryFirst b ↔ a = b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.FryThenBakeOrder
