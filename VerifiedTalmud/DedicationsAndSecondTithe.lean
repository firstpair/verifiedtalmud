import VerifiedTalmud.Catalog
/-! 4:2:5. The first flag says the tithe is not the owner’s property; the second that people usually add to their dedications. Without either, dedications and Second Tithe would not differ. Since people usually add to their dedications, dedications differ whatever view is taken about ownership. -/
namespace Talmud.DedicationsAndSecondTithe
open Catalog

def words : List String := ["רִבִּי", "יוֹנָה", "בָּעֵי", "כְּמָאן", "דְּאָמַר", "אֵינוֹ", "כִּנְכָסָיו.", "בְּרַם", "כְּמָאן", "דְּאָמַר", "כִּנְכָסָיו", "הוּא.", "מָה", "בֵּין", "הֶקְדֵּשׁ", "וּמָה", "בֵּין", "מַעֲשֵׂר", "שֵׁינִי.", "אָמַר", "רִבִּי", "יוֹסֵי", "לֹא", "כֵן", "כְּבָר", "אִיתְמַר", "טַעֲמָא", "שֶׁכֵּן", "אָדָם", "מָצוּי", "לִהְיוֹת", "מַרְבֶּה", "בְּהֶקְדֵּישׁוֹ."]

abbrev differs (notHisProperty addsToDedications : Bool) : Bool := notHisProperty || addsToDedications

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 0).take 3 = ["רִבִּי", "יוֹנָה", "בָּעֵי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     (words.drop 7).take 12 = ["בְּרַם", "כְּמָאן", "דְּאָמַר", "כִּנְכָסָיו", "הוּא.", "מָה", "בֵּין", "הֶקְדֵּשׁ", "וּמָה", "בֵּין", "מַעֲשֵׂר", "שֵׁינִי."]) ∧
    (differs false false = false ∧ differs true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     (words.drop 27).take 6 = ["שֶׁכֵּן", "אָדָם", "מָצוּי", "לִהְיוֹת", "מַרְבֶּה", "בְּהֶקְדֵּישׁוֹ."]) ∧
    (differs p true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.DedicationsAndSecondTithe
