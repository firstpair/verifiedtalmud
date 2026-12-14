import VerifiedTalmud.Catalog
/-! 8:4:1. Codes name the use that sets the minimum: 1 the first tanna’s, 2 Rabbi Yehuda’s, 3 Rabbi Neḥemya’s. They label opinions and are not sizes. For clay Rabbi Yehuda measures by making a stand instead of the opening of a goldsmith’s oven. The first tanna measures by smearing a little girl, Rabbi Yehuda by treating a temple, and Rabbi Neḥemya by preparing make-up. -/
namespace Talmud.LimeForTheTempleOrForMakeUp
open Catalog

def words : List String := ["משנה:", "דֶּבֶק", "כְּדֵי", "לִתֵּן", "בְּרֹאשׁ", "הַשַּׁבְשֶׁבֶת.", "חַרְסִית", "כְּדֵי", "לַעֲשׂוֹת", "פִּי", "כוּר", "שֶׁל", "צוֹרְפֵי", "זָהָב.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "כְּדֵי", "לַעֲשׂוֹת", "פִּטְפּוּט.", "סוּבִּין", "כְּדֵי", "לִתֵּן", "עַל", "פִּי", "כוּר", "שֶׁל", "צוֹרְפֵי", "זָהָב.", "סִיד", "כְּדֵי", "לָסוּד", "קְטַנָּה", "שֶׁבַּבָּנוֹת", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "כְּדֵי", "לַעֲשׂוֹת", "כִּלְכּוּל.", "רִבִּי", "נְחֶמְיָה", "אוֹמֵר", "כְּדֵי", "לַעֲשׂוֹת", "אַנְדִּיפִי:"]

def purposeOf (lime : Bool) (p : Person) : Nat := if p = «rabbi-yehudah-b-ilai» then 2 else if lime && p = «rabbi-nehemiyah» then 3 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 11).take 6 = ["שֶׁל", "צוֹרְפֵי", "זָהָב.", "רִבִּי", "יְהוּדָה", "אוֹמֵר"]) else
  if p = «rabbi-nehemiyah» then decide ((words.drop 40).take 3 = ["רִבִּי", "נְחֶמְיָה", "אוֹמֵר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 6).take 8 = ["חַרְסִית", "כְּדֵי", "לַעֲשׂוֹת", "פִּי", "כוּר", "שֶׁל", "צוֹרְפֵי", "זָהָב."]) ∧
    (purposeOf false «rabbi-yehudah-b-ilai» = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 40).take 6 = ["רִבִּי", "נְחֶמְיָה", "אוֹמֵר", "כְּדֵי", "לַעֲשׂוֹת", "אַנְדִּיפִי:"]) ∧
    (purposeOf true «rabbi-yehudah-b-ilai» = 2 ∧ purposeOf true «rabbi-nehemiyah» = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LimeForTheTempleOrForMakeUp
