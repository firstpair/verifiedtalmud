import VerifiedTalmud.Catalog
/-! 2:2:4. Compare the Sages’ inclusion with Rabbi Tarfon’s olive-only rule. Colocynth is a concrete witness separating them even before considering local shortages. Rabbi Yoḥanan ben Nuri names sesame for Babylonia, walnut for Media and radish for Alexandria. Treat each reported oil as the community’s only supply. The separate case of naphtha is outside this comparison. -/
namespace Talmud.ColocynthAndTheRegionalLampOils
open Catalog

def words : List String := ["וַחֲכָמִים", "מַתִּירִין", "בְּכָל", "הַשְּׁמָנִין.", "(תְּנִי.)", "בְשֶׁמֶן", "פַּקּוּעוֹת."]

def context2s2p5 : List String := ["רִבִּי", "טַרְפוֹן", "אוֹמֵר", "אֵין", "מַדְלִיקִין", "אֶלָּא", "בְשֶׁמֶן", "זַיִת", "בִּלְבַד.", "עָמַד", "לוֹ", "רִבִּי", "יוֹחָנָן", "בֶּן", "נוּרִי", "עַל", "רַגְלָיו", "וְאָמַר.", "אִם", "כֵּן", "מַה", "יַעֲשׂוּ", "אַנְשֵׂי", "בָבֶל", "שֶׁאֵין", "לָהֶן", "אֶלָּא", "שֶׁמֶן", "שׁוּמְשְׁמִין.", "מַה", "יַעֲשׂוּ", "אַנְשֵׂי", "מָדַי", "שֶׁאֵין", "לָהֶן", "אֶלָּא", "שֶׁמֶן", "אֱגוֹזֵים", "בִּלְבַד.", "מַה", "יַעֲשׂוּ", "אַנְשֵׂי", "אַלֶכְסַנְדְּרִיאָה", "שֶׁאֵין", "לָהֶן", "אֶלָּא", "שֶׁמֶן", "צְנוֹנוֹת.", "מַה", "יַעֲשׂוּ", "אַנְשֵׂי", "קַפּוֹדָקִיָּא", "שֶׁאֵין", "לָהֶן", "לֹא", "כָךְ", "וְלֹא", "כָךְ", "(אֶלָּא", "נֶפְט).", "אֶלָּא", "אֵין", "לָךְ", "אֶלָּא", "מַה", "שֶׁהִתִּירוּ", "רִאשׁוֹנִים", "בִּלְבַד."]
inductive Oil where
  | olive | colocynth | sesame | walnut | radish
  deriving DecidableEq
def usable (oliveOnly : Bool) (oil : Oil) := !oliveOnly || oil == .olive
def localOils : List Oil := [.sesame, .walnut, .radish]
def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((context2s2p5.drop 0).take 9 = ["רִבִּי", "טַרְפוֹן", "אוֹמֵר", "אֵין", "מַדְלִיקִין", "אֶלָּא", "בְשֶׁמֶן", "זַיִת", "בִּלְבַד."]) else
  if p = «rabbi-yohanan-b-nuri» then decide ((context2s2p5.drop 11).take 4 = ["רִבִּי", "יוֹחָנָן", "בֶּן", "נוּרִי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 0).take 4 = ["וַחֲכָמִים", "מַתִּירִין", "בְּכָל", "הַשְּׁמָנִין."] ∧
     (words.drop 5).take 2 = ["בְשֶׁמֶן", "פַּקּוּעוֹת."]) ∧
    (usable false .colocynth = true ∧ usable true .colocynth = false ∧ usable true .olive = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (only : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 0).take 4 = ["וַחֲכָמִים", "מַתִּירִין", "בְּכָל", "הַשְּׁמָנִין."]) ∧
    (((context2s2p5.drop 22).take 7 = ["אַנְשֵׂי", "בָבֶל", "שֶׁאֵין", "לָהֶן", "אֶלָּא", "שֶׁמֶן", "שׁוּמְשְׁמִין."] ∧ (context2s2p5.drop 31).take 8 = ["אַנְשֵׂי", "מָדַי", "שֶׁאֵין", "לָהֶן", "אֶלָּא", "שֶׁמֶן", "אֱגוֹזֵים", "בִּלְבַד."] ∧ (context2s2p5.drop 41).take 7 = ["אַנְשֵׂי", "אַלֶכְסַנְדְּרִיאָה", "שֶׁאֵין", "לָהֶן", "אֶלָּא", "שֶׁמֶן", "צְנוֹנוֹת."]) ∧ ((localOils.filter (usable only)).length = (if only then 0 else 3))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases only <;> decide

end Talmud.ColocynthAndTheRegionalLampOils
