import VerifiedTalmud.Catalog
/-! 5:2:5–6. The flags mark giving too little and giving too much. Too little leaves the tithes in order and the produce spoiled; too much the reverse. Rebbi Yose is taken as Rebbi Yose bar Zevida, an assumed identification. The flags mark second tithe and heave of the tithe. 0 is the north for first tithe, 1 the south for second tithe, 2 the far north for heave of the tithe. -/
namespace Talmud.CourtStipulationOnTithes
open Catalog

def paragraph5 : List String := ["מַעֲשֵׂר", "וְאַחַר", "כַּךְ", "תְּרוּמָה", "נִמְצָא", "מַקְדִּים.", "תְּרוּמָה", "וְאַחַר", "כַּךְ", "מַעֲשֵׂר", "נִמְצָא", "אוֹ", "פּוֹחֵת", "מִמַּעְשְׂרוֹתָיו", "אוֹ", "מוֹסִיף", "עַל", "מַעְשְׂרוֹתָיו", "כְּהָדָא", "דְתַנִּי", "הַפּוֹחֵת", "מִמַּעְשְׂרוֹתָיו", "מַעְשְׂרוֹתָיו", "מְתוּקָּנִין", "וּפֵירוֹתָיו", "מְקוּלְקָלִין.", "הַמַּעֲדִיף", "עַל", "מַעְשְׂרוֹתָיו", "מַעְשְׂרוֹתָיו", "מְקוּלְקָלִין", "וּפֵירוֹתָיו", "מְתוּקָּנִין.", "אָמַר", "רִבִּי", "יוֹסֵי", "בְּסָמוּךְ", "עַל", "לִתְנַיי", "בֵּית", "דִּין", "הוּא.", "מַהוּ", "תְּנַיי", "בֵּית", "דִּין.", "עַד", "מַקוֹם", "שֶׁהַדַּעַת", "טוֹעָה."]
def paragraph6 : List String := ["מַהוּ", "תְּנַיי", "בֵּית", "דִּין.", "אָמַר", "רִבִּי", "יוֹחָנָן", "כְּדֵי", "שֶׁיְּהֵא", "קוֹבֵעַ", "מַעֲשֵׂר", "רִאשׁוֹן", "בִּצְפוֹנוֹ", "וּמַעֲשֵׂר", "שֵׁינִי", "לִדְרוֹמוֹ", "וּתְרוּמַת", "מַעֲשֵׂר", "בִּצְפוֹן", "צְפוֹנוֹ.", "מַהוּ", "תְּנַיי", "בֵּית", "דִּין.", "הוּא", "לִכְשֶׁיִּפָּדֶה", "מַעֲשֵׂר", "שֵׁנִי", "שֶׁבְּעוֹדֶף", "פָּדוּי.", "עַד", "כְדוֹן", "בְּיָבֵשׁ", "בְּלַח."]

def words : List String := paragraph5 ++ paragraph6
abbrev tithesOk (lessens adds : Bool) : Bool := !adds
abbrev produceOk (lessens adds : Bool) : Bool := !lessens
abbrev side (secondTithe terumatMaaser : Bool) : Nat := if terumatMaaser then 2 else if secondTithe then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 33).take 4 = ["אָמַר", "רִבִּי", "יוֹסֵי", "בְּסָמוּךְ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 54).take 4 = ["אָמַר", "רִבִּי", "יוֹחָנָן", "כְּדֵי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 20).take 4 = ["הַפּוֹחֵת", "מִמַּעְשְׂרוֹתָיו", "מַעְשְׂרוֹתָיו", "מְתוּקָּנִין"]) ∧
    (tithesOk true false = true ∧ produceOk true false = false ∧ tithesOk false true = false ∧ produceOk false true = true ∧ tithesOk b false = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 60).take 6 = ["מַעֲשֵׂר", "רִאשׁוֹן", "בִּצְפוֹנוֹ", "וּמַעֲשֵׂר", "שֵׁינִי", "לִדְרוֹמוֹ"]) ∧
    (side false false = 0 ∧ side true false = 1 ∧ side f true = 2) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.CourtStipulationOnTithes
